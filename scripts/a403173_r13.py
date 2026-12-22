#!/usr/bin/env python3
"""Build the A403173 order-13 certificate from LC_Solver/Certificates_v7.

Use the archive at 0999c433fbb2649b2b499dc25279eb69cbe5a2f3.
Run from the repository root, then lake build +PrimeComplete.A403173Data.All.
The generator is untrusted. Lean checks each row, both ends of each range,
and the exact list of parameters. Unlike the A141399 importer, the last
column factors Q times B, not B.
"""
import gzip
import json
import sys
from pathlib import Path

from import_pell_certificates import PRIMES, balanced, read_shard

ROOT = Path("PrimeComplete/A403173Data")
NS = "PrimeComplete.Track0.R13"
HEADER = f"""
open PrimeComplete.PellCertificate.Compact
namespace {NS}
set_option maxRecDepth 16384
set_option maxHeartbeats 0
"""


def generate(archive):
    size = json.loads((archive / "format.json").read_text())["shard_size"]
    ROOT.mkdir(exist_ok=False)
    records = []
    for lo in range(1, 8192, size):
        hi = min(lo + size, 8192)
        shard = archive / "order_13" / f"masks_{lo:06d}_{hi-1:06d}.jsonl.gz"
        with gzip.open(shard, "rt") as f:
            for (_, row), line in zip(read_shard(archive, 13, lo, hi), f, strict=True):
                data = json.loads(line)
                fs = [(p, e + int(int(data["Q"]) % p == 0))
                      for p, e in zip(PRIMES[:13], data["exponents"], strict=True)]
                factors = ", ".join(f"({p}, {e})" for p, e in fs if e)
                records.append(row.rsplit(", [", 1)[0] + ", [" + factors + "]⟩")
    assert len(records) == 8191
    ends = {}
    proofs = []
    for i, offset in enumerate(range(0, len(records), 64)):
        name = f"Part{i:03d}"
        rows = records[offset:offset+64]
        lo, hi = offset + 1, offset + 1 + len(rows)
        parent = ends.get(i % 3, "PrimeComplete.Track0.A403173R13")
        ends[i % 3] = f"PrimeComplete.A403173Data.{name}"
        body = f"import {parent}\n" + HEADER + f"namespace {name}\n"
        body += "def rows : List CompactRow := [\n" + ",\n".join(rows) + "]\n"
        body += f"""
theorem covered : Covers {lo} {hi} := by
  apply chunk rows
  · native_decide
  · decide +kernel
end {name}
end {NS}
"""
        (ROOT / f"{name}.lean").write_text(body)
        proofs.append(f"{name}.covered")
    body = "".join(f"import {end}\n" for end in ends.values()) + HEADER
    proof = balanced(proofs, lambda a, b: f"(join {a} {b})")
    body += f"theorem coverage : Covers 1 8192 :=\n  {proof}\nend {NS}\n"
    (ROOT / "Coverage.lean").write_text(body)
    (ROOT / "All.lean").write_text("import PrimeComplete.Track0.A403173Through13\n"
                                  "#print axioms PrimeComplete.Track0.A403173_through_13\n")
    print(f"Generated {len(records)} rows in {len(proofs)} parts.")


if __name__ == "__main__":
    generate(Path(sys.argv[1]))
