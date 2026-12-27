#!/usr/bin/env python3
"""Preserve and verify the exact R13 CI artifact ZIPs, without rebuilding proofs.

The version-controlled manifest is the independent reference. A successful
archive check establishes byte identity, not mathematical correctness.
"""
import argparse
import concurrent.futures
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import re
import shutil
import stat
import subprocess
import time
import zipfile

HERE = Path(__file__).resolve().parent
MANIFEST = HERE / "archive_manifest.json"
ZIP_NAME = "A141399-R13-closure-v1-evidence.zip"
BLOCKS = {49840865595: (35, 4), 49840865636: (39, 16),
          49551038747: (45, 32), 49701918145: (51, 128)}
OTHER = {49971859839: "kernel-a141399-assembly-evidence",
         49971859847: "r13-witness-evidence"}
RUN_FIELDS = ("id", "name", "path", "head_sha", "head_branch", "status",
              "conclusion", "created_at", "run_attempt", "html_url")
ART_FIELDS = ("id", "name", "size_in_bytes", "digest")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def expected_names(run_id):
    if run_id in BLOCKS:
        block, count = BLOCKS[run_id]
        return ({f"block{block}-{kind}-{i}" for kind in ("shard", "replay")
                 for i in range(count)} | {f"block{block}-final-audit"})
    return {OTHER[run_id]}


def load_manifest():
    raw = MANIFEST.read_bytes()
    m = json.loads(raw)
    require(m["format"] == 1 and m["repository"] == "kenatiod/PrimeCompleteLean",
            "wrong archive manifest")
    runs = [r["run"]["id"] for r in m["runs"]]
    require(len(runs) == len(BLOCKS) + len(OTHER)
            and set(runs) == set(BLOCKS) | set(OTHER), "wrong run coverage")
    ids = set()
    for entry in m["runs"]:
        run, artifacts = entry["run"], entry["artifacts"]
        require(run["conclusion"] == "success" and run["status"] == "completed",
                "unsuccessful run in manifest")
        names = [a["name"] for a in artifacts]
        require(len(names) == len(set(names))
                and set(names) == expected_names(run["id"]), "wrong artifact coverage")
        for a in artifacts:
            require(type(a["id"]) is int and a["id"] > 0 and a["id"] not in ids
                    and type(a["size_in_bytes"]) is int and a["size_in_bytes"] > 0
                    and re.fullmatch(r"sha256:[0-9a-f]{64}", a["digest"]),
                    "invalid or duplicated artifact metadata")
            ids.add(a["id"])
    require(len(ids) == 366, "wrong total artifact count")
    return raw, m


def gh(*args):
    for attempt in range(4):
        try:
            return subprocess.check_output(["gh", "api", *args])
        except subprocess.CalledProcessError:
            if attempt == 3:
                raise
            time.sleep(2 ** attempt)


def check_remote(m):
    repo = m["repository"]
    for entry in m["runs"]:
        expected = entry["run"]
        rid = expected["id"]
        live = json.loads(gh(f"repos/{repo}/actions/runs/{rid}"))
        require(all(live[k] == expected[k] for k in RUN_FIELDS),
                f"run identity or status changed: {rid}")
        pages = json.loads(gh("--paginate", "--slurp",
                              f"repos/{repo}/actions/runs/{rid}/artifacts?per_page=100"))
        listed = [a for page in pages for a in page["artifacts"]]
        by_id = {a["id"]: a for a in listed}
        require(len(listed) == len(by_id) == len(entry["artifacts"])
                and set(by_id) == {a["id"] for a in entry["artifacts"]},
                f"artifact coverage changed: {rid}")
        for a in entry["artifacts"]:
            live_a = by_id[a["id"]]
            require(not live_a["expired"] and all(live_a[k] == a[k] for k in ART_FIELDS),
                    f"artifact changed or expired: {rid}/{a['name']}")
        print(f"PASS pinned run {rid}: {len(listed)} exact artifact IDs", flush=True)
    for key in ("verified_head", "verified_checkout"):
        commit = json.loads(gh(f"repos/{repo}/git/commits/{m[key]}"))
        require(commit["tree"]["sha"] == m["verified_tree"], f"tree mismatch: {key}")


def members(z):
    """Reject ambiguous, duplicate, traversing, symlink and nonregular paths."""
    seen = set()
    for info in z.infolist():
        name = info.filename
        path = PurePosixPath(name)
        bits = name.rstrip("/").split("/")
        mode = (info.external_attr >> 16) & 0o170000
        require(not path.is_absolute() and bool(path.parts)
                and all(x not in ("", ".", "..") for x in bits)
                and not any(x in name for x in ("\\", ":", "\x00"))
                and path.as_posix().casefold() not in seen
                and mode in (0, stat.S_IFREG, stat.S_IFDIR),
                f"unsafe or duplicate ZIP entry: {name}")
        seen.add(path.as_posix().casefold())
        yield info, path


def artifact_bytes(data, a):
    require(len(data) == a["size_in_bytes"] and "sha256:" + sha(data) == a["digest"],
            f"artifact byte/digest mismatch: {a['name']}")
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        names = {str(p) for i, p in members(z) if not i.is_dir()}
        require(z.testzip() is None, f"bad CRC: {a['name']}")
        if "-shard-" in a["name"]:
            require("manifest.json" in names, f"missing shard manifest: {a['name']}")
        if "-replay-" in a["name"]:
            require("receipt.json" in names, f"missing replay receipt: {a['name']}")


def entries(m):
    return [(f"runs/{entry['run']['id']}/{a['name']}.zip", entry["run"]["id"], a)
            for entry in m["runs"] for a in entry["artifacts"]]


def write_entry(z, name, data):
    info = zipfile.ZipInfo(name, (2026, 12, 17, 0, 0, 0))
    info.create_system = 3
    info.external_attr = 0o100644 << 16
    info.compress_type = zipfile.ZIP_STORED
    z.writestr(info, data)


def fetch_one(repo, item):
    name, _, a = item
    data = gh(f"repos/{repo}/actions/artifacts/{a['id']}/zip")
    artifact_bytes(data, a)
    return name, data


def verify(path, raw, m):
    expected = {name for name, _, _ in entries(m)} | {"archive_manifest.json"}
    with zipfile.ZipFile(path) as z:
        actual = [str(p) for _, p in members(z)]
        require(len(actual) == len(expected) and set(actual) == expected,
                "inexact archive coverage")
        require(z.read("archive_manifest.json") == raw,
                "archive manifest differs from version-controlled manifest")
        for name, _, a in entries(m):
            artifact_bytes(z.read(name), a)
        require(z.testzip() is None, "outer archive CRC failure")
    print(f"PASS {len(expected)-1} original artifact ZIPs: exact IDs, hashes, sizes and CRCs",
          flush=True)


def collect(out, raw, m):
    require(not out.exists() and not out.with_suffix(".zip.sha256").exists(),
            f"refusing to overwrite {out} or its checksum")
    check_remote(m)
    out.parent.mkdir(parents=True, exist_ok=True)
    tmp = out.with_suffix(".tmp")
    require(not tmp.exists(), f"refusing to overwrite {tmp}")
    try:
        with zipfile.ZipFile(tmp, "x") as z:
            write_entry(z, "archive_manifest.json", raw)
            with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
                for name, data in pool.map(lambda item: fetch_one(m["repository"], item),
                                           entries(m)):
                    write_entry(z, name, data)
                    print(f"Archived {name}", flush=True)
        verify(tmp, raw, m)
        tmp.rename(out)
    finally:
        if tmp.exists():
            tmp.unlink()
    with out.with_suffix(".zip.sha256").open("x", encoding="ascii") as f:
        f.write(f"{sha(out.read_bytes())}  {out.name}\n")
    print(f"PASS archive written: {out}", flush=True)


def destination(root, rid, a):
    name = a["name"]
    if rid in BLOCKS:
        block, _ = BLOCKS[rid]
        if "-shard-" in name:
            return root / f"block{block}" / "shards" / name
        if "-replay-" in name:
            return root / f"block{block}" / "receipts" / name
    return root / "audits" / str(rid) / name


def extract(path, root, raw, m):
    # Do not expose partially checked or unpredictable compiled files.
    require(not root.exists(), f"refusing to overwrite {root}")
    verify(path, raw, m)
    root.mkdir(parents=True)
    try:
        with zipfile.ZipFile(path) as z:
            for name, rid, a in entries(m):
                dest = destination(root, rid, a)
                dest.mkdir(parents=True, exist_ok=False)
                with zipfile.ZipFile(io.BytesIO(z.read(name))) as inner:
                    for info, rel in members(inner):
                        target = dest.joinpath(*rel.parts)
                        if info.is_dir():
                            target.mkdir(parents=True, exist_ok=True)
                        else:
                            target.parent.mkdir(parents=True, exist_ok=True)
                            with target.open("xb") as f, inner.open(info) as src:
                                shutil.copyfileobj(src, f)
    except BaseException:
        shutil.rmtree(root)
        raise
    print(f"PASS extracted validated shards, receipts and audit evidence to {root}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="mode", required=True)
    for mode in ("collect", "verify", "extract"):
        p = sub.add_parser(mode)
        p.add_argument("archive", type=Path)
        if mode == "extract":
            p.add_argument("dest", type=Path)
    args = parser.parse_args()
    raw, manifest = load_manifest()
    if args.mode == "collect":
        collect(args.archive, raw, manifest)
    elif args.mode == "verify":
        verify(args.archive, raw, manifest)
    else:
        extract(args.archive, args.dest, raw, manifest)


if __name__ == "__main__":
    main()
