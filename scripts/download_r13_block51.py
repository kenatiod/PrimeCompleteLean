#!/usr/bin/env python3
"""Download the exact block51 artifact set, using the paginated REST API.

The download-artifact action lists only the first 200 historical artifacts.
Do not weaken the existing exact coverage or certificate manifest checks.
"""
import concurrent.futures
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import subprocess
import time
import zipfile

REPO = "kenatiod/PrimeCompleteLean"
RUN = 49701918145
COUNT = 128
ROOT = Path("r13-downloads/block51")


def gh(*args):
    for attempt in range(4):
        try:
            return subprocess.check_output(["gh", "api", *args])
        except subprocess.CalledProcessError:
            if attempt == 3:
                raise
            time.sleep(2 ** attempt)


def exact_artifacts():
    expected = {f"block51-{kind}-{i}" for kind in ("shard", "replay")
                for i in range(COUNT)}
    pages = json.loads(gh("--paginate", "--slurp",
                         f"repos/{REPO}/actions/runs/{RUN}/artifacts?per_page=100"))
    records = [a for page in pages for a in page["artifacts"]
               if a["name"].startswith(("block51-shard-", "block51-replay-"))]
    names = [a["name"] for a in records]
    if len(names) != len(expected) or set(names) != expected:
        raise ValueError(f"artifact listing mismatch: missing={expected-set(names)}, extra={set(names)-expected}")
    if len({a["id"] for a in records}) != len(expected) or any(a["expired"] for a in records):
        raise ValueError("duplicate ID or expired artifact")
    return records


def download(a):
    name = a["name"]
    kind = "shards" if name.startswith("block51-shard-") else "receipts"
    dest = ROOT / kind / name
    dest.mkdir(parents=True, exist_ok=False)
    data = gh(f"repos/{REPO}/actions/artifacts/{a['id']}/zip")
    if a.get("digest") and a["digest"] != "sha256:"+hashlib.sha256(data).hexdigest():
        raise ValueError(f"artifact ZIP digest mismatch: {name}")
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        seen = set()
        for entry in z.infolist():
            path = PurePosixPath(entry.filename)
            if (path.is_absolute() or ".." in path.parts or not path.parts
                    or "\\" in entry.filename or path in seen
                    or (entry.external_attr >> 16) & 0o170000 == 0o120000):
                raise ValueError(f"unsafe or duplicate ZIP entry: {entry.filename}")
            seen.add(path)
            if not entry.is_dir():
                target = dest.joinpath(*path.parts)
                target.parent.mkdir(parents=True, exist_ok=True)
                with target.open("xb") as f:
                    f.write(z.read(entry))
    if not (dest / ("manifest.json" if kind == "shards" else "receipt.json")).is_file():
        raise ValueError(f"missing expected artifact manifest: {name}")
    return name


def main():
    records = exact_artifacts()
    print(f"PASS paginated listing: {len(records)} unique unexpired artifacts", flush=True)
    with concurrent.futures.ThreadPoolExecutor(max_workers=8) as pool:
        for name in pool.map(download, records):
            print("Downloaded", name, flush=True)
    for kind, prefix in [("shards", "block51-shard"), ("receipts", "block51-replay")]:
        actual = {p.name for p in (ROOT/kind).iterdir()}
        expected = {f"{prefix}-{i}" for i in range(COUNT)}
        if actual != expected:
            raise ValueError(f"{kind}: missing={expected-actual}, extra={actual-expected}")
    print("PASS exact downloaded coverage: 128 producer shards and 128 replay receipts", flush=True)


if __name__ == "__main__":
    main()
