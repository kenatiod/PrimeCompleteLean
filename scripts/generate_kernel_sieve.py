#!/usr/bin/env python3
"""Generate kernel-only sieve chunks and strict audit from fixed interval endpoints."""
import json
from pathlib import Path

BASE = Path("PrimeComplete/Track0/SieveGenerated")
MODULE = "PrimeComplete.Track0.SieveGenerated"
NS = "PrimeComplete.Track0.KernelSieve.Generated"
BASE.mkdir(parents=True, exist_ok=True)
chunks = []
audit = [
    "PrimeComplete.Track0.KernelSieve.pairSieve_spec",
    "PrimeComplete.Track0.KernelSieve.mem_chunk",
    "PrimeComplete.Track0.KernelSieve.rangeCatalogue_of_chunk",
    "PrimeComplete.Track0.KernelSieve.rangeCatalogue_append",
    "PrimeComplete.Track0.KernelSieve.knownStarts_valid",
    "PrimeComplete.Track0.KernelSieve.knownStarts_card",
]
for i, lo in enumerate(range(1, 633556, 10000), 1):
    hi = min(lo + 10000, 633556)
    name = f"Chunk{i:03d}"
    chunks.append(name)
    ns = f"{NS}.{name}"
    (BASE / f"{name}.lean").write_bytes(f"""import PrimeComplete.Track0.KernelSieveCatalogue

namespace {ns}

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem check : chunk {lo} {hi-lo} =
    knownStarts.filter (fun m => decide ({lo} ≤ m ∧ m < {hi})) := by
  decide +kernel

theorem exactRange : RangeCatalogue {lo} {hi} :=
  rangeCatalogue_of_chunk (by decide) (by decide) check

end {ns}
""".encode("utf-8"))
    audit += [f"{ns}.check", f"{ns}.exactRange"]

def balanced(items):
    if len(items) == 1:
        return items[0]
    k = len(items)//2
    return f"(rangeCatalogue_append {balanced(items[:k])} {balanced(items[k:])})"

body = "\n".join(f"import {MODULE}.{c}" for c in chunks)
body += f"\n\nnamespace {NS}\n\n"
body += "theorem fullRange : RangeCatalogue 1 633556 :=\n  "
body += balanced([f"{c}.exactRange" for c in chunks]) + "\n\n"
body += """theorem finite_catalogue (m : ℕ) (hm : 0 < m) (hb : m ≤ 633555) :
    Brocard.PairPrimeComplete m ↔ m ∈ knownStarts :=
  fullRange m (by omega) (by omega)

theorem bounded_catalogue :
    {m : ℕ | 0 < m ∧ m ≤ 633555 ∧ Brocard.PairPrimeComplete m} =
      {m : ℕ | m ∈ knownStarts} := by
  ext m
  change (0 < m ∧ m ≤ 633555 ∧ Brocard.PairPrimeComplete m) ↔ m ∈ knownStarts
  constructor
  · rintro ⟨hp,hb,hc⟩
    exact (finite_catalogue m hp hb).mp hc
  · intro hm
    obtain ⟨hp,hb⟩ := knownStarts_valid m hm
    exact ⟨hp,hb,(finite_catalogue m hp hb).mpr hm⟩
"""
body += f"\nend {NS}\n"
(BASE / "All.lean").write_bytes(body.encode("utf-8"))
audit += [f"{NS}.{name}" for name in ("fullRange", "finite_catalogue", "bounded_catalogue")]
(BASE / "Audit.lean").write_bytes((f"import {MODULE}.All\n\nset_option pp.fullNames true\n\n" +
    "\n".join("#print axioms " + n for n in audit) + "\n").encode("utf-8"))
(BASE / "axiom_policy.json").write_bytes((json.dumps(
    {"standard_axioms": ["propext", "Classical.choice", "Quot.sound"],
     "packages": {"root": {n: [] for n in audit}}}, indent=2) + "\n").encode("utf-8"))
print(f"Generated {len(chunks)} chunks covering 633555 starts; {len(audit)} audit declarations")
