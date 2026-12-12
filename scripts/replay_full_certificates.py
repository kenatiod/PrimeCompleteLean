#!/usr/bin/env python3
"""Independent replay of every production certificate chunk in 12 partitions."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

OUT = Path("replay-evidence")
EXPORTER = Path("replay-tools/exporter/.lake/build/bin/lean4export").resolve()
NANODA = Path("replay-tools/nanoda/target/release/nanoda_bin").resolve()
DIGEST = "4337604348f3364aa860219b833cec0e566a9c925a8cb669f25f2102641b51f8"
PARTITIONS = 12


def targets(manifest):
    data = manifest.read_bytes()
    if hashlib.sha256(data).hexdigest() != DIGEST:
        raise ValueError("wrong production manifest")
    result = []
    for line in data.decode("utf-8").splitlines():
        _, path = line.split("  ", 1)
        if re.fullmatch(r"PrimeComplete/Certificates/Generated/Through13/Order\d{2}/Chunk\d{4}\.lean", path):
            label = Path(path).parent.name + "-" + Path(path).stem
            suffix = ".".join(Path(path).with_suffix("").parts[-2:])
            module = "PrimeComplete.Certificates.Generated.Through13." + suffix
            theorem = "PrimeComplete.PellCertificate.Compact.Generated.Through13." + suffix + ".rangeBounds"
        elif re.fullmatch(r"PrimeComplete/Track0/SieveGenerated/Chunk\d{3}\.lean", path):
            label = "Sieve-" + Path(path).stem
            module = "PrimeComplete.Track0.SieveGenerated." + Path(path).stem
            theorem = "PrimeComplete.Track0.KernelSieve.Generated." + Path(path).stem + ".exactRange"
        else:
            continue
        result.append((label, module, theorem))
    if len(result) != 324 or sum(x[0].startswith("Sieve-") for x in result) != 64:
        raise ValueError("unexpected production chunk count")
    if len({x[0] for x in result}) != len(result):
        raise ValueError("duplicate chunk label")
    return result


def run(args, log):
    with log.open("wb") as f:
        subprocess.run(["/usr/bin/time", "-v", *map(str, args)], stdout=f,
                       stderr=subprocess.STDOUT, check=True)
    print(log.read_text(), flush=True)


def replay(label, module, theorem):
    print(f"Replay {label}: {theorem}", flush=True)
    run(["lake", "build", "+" + module], OUT / f"{label}-build.log")
    run(["lake", "env", "leanchecker", "-v", module], OUT / f"{label}-replay.log")
    source = OUT / f"{label}.ndjson"
    with source.open("wb") as f, (OUT / f"{label}-export.log").open("wb") as log:
        subprocess.run(["/usr/bin/time", "-v", "lake", "env", str(EXPORTER),
                        module, "--", theorem], stdout=f, stderr=log, check=True)
    if source.stat().st_size == 0:
        raise ValueError(f"empty export: {label}")
    with source.open("rb") as f:
        digest = hashlib.file_digest(f, "sha256").hexdigest()
    (OUT / f"{label}.sha256").write_text(f"{digest}  {source.name}\n")
    cfg = {
        "export_file_path": str(source),
        "num_threads": 1,
        "stack_size_bytes": 268435456,
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "unpermitted_axiom_hard_error": True,
        "unsafe_permit_all_axioms": False,
        "nat_extension": True,
        "string_extension": True,
        "pp_declars": [theorem],
        "pp_to_stdout": True,
        "print_success_message": True,
    }
    config = OUT / f"{label}-nanoda.json"
    config.write_text(json.dumps(cfg, indent=2) + "\n")
    log = OUT / f"{label}-nanoda.log"
    run([NANODA, config], log)
    m = re.search(r"Checked (\d+) declarations with no errors", log.read_text())
    if not m or int(m[1]) == 0:
        raise ValueError(f"missing clean nanoda success message: {label}")
    record = {"label": label, "module": module, "theorem": theorem,
              "sha256": digest, "bytes": source.stat().st_size,
              "declarations": int(m[1])}
    # Keep reproducible hashes, configuration and logs; avoid retaining hundreds
    # of redundant dependency exports. A failed check retains its export.
    source.unlink()
    print(f"PASS {label}: {digest}", flush=True)
    return record


def aggregate(root):
    all_records = []
    for i in range(PARTITIONS):
        folder = root / f"certificate-replay-{i}"
        expected = targets(folder / "generated-sources.sha256")[i::PARTITIONS]
        records = json.loads((folder / "completed.json").read_text())
        if [(r["label"], r["module"], r["theorem"]) for r in records] != expected:
            raise ValueError(f"partition {i} coverage mismatch")
        for r in records:
            label = r["label"]
            if not re.fullmatch(r"[0-9a-f]{64}", r["sha256"]):
                raise ValueError(f"bad export hash: {label}")
            if (folder / f"{label}.sha256").read_text().split()[0] != r["sha256"]:
                raise ValueError(f"export hash record mismatch: {label}")
            if not re.search(r"Checked \d+ declarations with no errors", (folder / f"{label}-nanoda.log").read_text()):
                raise ValueError(f"missing success log: {label}")
        all_records.extend(records)
    if len(all_records) != 324 or len({r["label"] for r in all_records}) != 324:
        raise ValueError("incomplete or overlapping coverage")
    report = {"source_manifest_sha256": DIGEST, "pell_chunks": 260,
              "sieve_chunks": 64, "records": sorted(all_records, key=lambda r: r["label"])}
    (root / "coverage.json").write_text(json.dumps(report, indent=2) + "\n")
    print("PASS complete certificate coverage: 260 Pell and 64 sieve chunks")


def main():
    p = argparse.ArgumentParser()
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--partition", type=int, choices=range(PARTITIONS))
    mode.add_argument("--aggregate", type=Path)
    a = p.parse_args()
    if a.aggregate is not None:
        aggregate(a.aggregate)
        return
    records = []
    for target in targets(OUT / "generated-sources.sha256")[a.partition::PARTITIONS]:
        records.append(replay(*target))
    (OUT / "completed.json").write_text(json.dumps(records, indent=2) + "\n")


if __name__ == "__main__":
    main()
