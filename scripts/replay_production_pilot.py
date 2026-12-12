#!/usr/bin/env python3
"""Scale test on actual order-13 production chunks, not full replay."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

OUT = Path("replay-evidence")
EXPORTER = Path("replay-tools/exporter/.lake/build/bin/lean4export").resolve()
NANODA = Path("replay-tools/nanoda/target/release/nanoda_bin").resolve()
ROOT = Path("PrimeComplete/Certificates/Generated/Through13/Order13")
MODULE = "PrimeComplete.Certificates.Generated.Through13.Order13"
NS = "PrimeComplete.PellCertificate.Compact.Generated.Through13.Order13"


def targets():
    chunks = sorted(ROOT.glob("Chunk*.lean"))
    if len(chunks) < 3:
        raise ValueError("expected at least three order-13 chunks")
    selected = {chunks[0], chunks[-1], max(chunks, key=lambda p: p.stat().st_size)}
    return {p.stem: (f"{MODULE}.{p.stem}", f"{NS}.{p.stem}.rangeBounds")
            for p in sorted(selected)}



def run(args, log):
    with log.open("wb") as f:
        subprocess.run(["/usr/bin/time", "-v", *map(str, args)], stdout=f,
                       stderr=subprocess.STDOUT, check=True)
    print(log.read_text(), flush=True)


def main():
    OUT.mkdir(exist_ok=True)
    parser = argparse.ArgumentParser()
    parser.add_argument("--build", action="store_true")
    args = parser.parse_args()
    for label, (module, theorem) in targets().items():
        if args.build:
            run(["lake", "build", "+" + module], OUT / f"{label}-build.log")
            continue
        print(f"Pilot {label}: {theorem}", flush=True)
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
        if "with no errors" not in log.read_text():
            raise ValueError(f"missing clean nanoda success message: {label}")
        print(f"PASS {label}: {digest}", flush=True)


if __name__ == "__main__":
    main()
