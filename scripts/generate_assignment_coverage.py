#!/usr/bin/env python3
"""Generate a closed Lean implication for each of the 18 parameters.

The CSV proposes witnesses. Lean proves that they suffice on the full
powerset, starting from a fundamental solution, coverage and smoothness.
"""
import csv
from ast import literal_eval
from collections import defaultdict
from pathlib import Path

from generate_order13_certificates import PRIMES, ROOT, bit, inverse, vector
from generate_odd_order13 import finset


def branch(d, cases):
    p = [q for q in PRIMES if d % q == 0]
    Q = [q for q in PRIMES[1:] if d % q]
    E = [q for q in PRIMES if d % q]
    a, b = int(cases[0][1]["a"]), int(cases[0][1]["b"])
    assert a*b == d
    m = len(p)
    z = [int(b % q == 0) for q in p]
    k = z.index(1)

    def row(q):
        return sum(bit(t, q) << j for j, t in enumerate(p))
    rows = []
    for i, q in enumerate(p):
        x = row(q)
        rows.append(x | (((x.bit_count() + bit(-1, q)) % 2) << i))
    rows += [0 if bit(-d, q) else row(q) for q in Q]
    inv = inverse(rows + [1 << k], m)
    mat = vector(vector(x >> i & 1 for i in range(m)) for x in inv)
    extra = "".join(f"if q.1 = {q} then ({vector(x >> (m+j) & 1 for x in inv)} : Fin {m} → F2) i else "
                    for j, q in enumerate(Q)) + "0"
    last = vector(x >> (m+len(Q)) & 1 for x in inv)
    bs = vector("true" if i else "false" for i in z)
    goals, proofs = [], []
    for n, r in cases:
        assert (int(r["a"]), int(r["b"])) == (a, b)
        side = r["test"]
        coef = f"{b} (E \\ W)" if side == "predecessor" else f"{a} W"
        S = finset(literal_eval(r[side + "_support"]))
        T = finset(literal_eval(r["rows"]))
        goals.append(f"fits {coef} {S} {T}")
        proofs.append(f"exact hw.{side} {S} {T} h{len(goals)} OddOrder13.no_support_{d}_{n}")
    goal = " ∨\n        ".join(goals)
    names = " | ".join(f"h{i+1}" for i in range(len(goals)))
    proof = "\n".join("  · " + x for x in proofs) if len(proofs)>1 else "  " + proofs[0]
    name = f"no_index_one_{d}"
    print(f"""
theorem {name} :
    ∀ {{f : Pell.Solution₁ ({d} : ℤ)}}, Pell.IsFundamental f → Odd f.x →
      (∀ q ∈ ({finset(Q)} : Finset ℕ), (q : ℤ) ∣ f.y) →
      IndexBounds.OddExternalSmooth {d} f.y {finset(Q)} → False := by
  let p : Fin {m} → ℕ := {vector(p)}
  let Q : Finset ℕ := {finset(Q)}
  let E : Finset ℕ := {finset(E)}
  let z : Fin {m} → Bool := {bs}
  let B : Matrix (Fin {m}) ((↥Q ⊕ Fin {m}) ⊕ Unit) F2 :=
    fun i r => match r with
    | Sum.inl (Sum.inr j) => ({mat} : Fin {m} → Fin {m} → F2) i j
    | Sum.inl (Sum.inl q) => {extra}
    | Sum.inr _ => ({last} : Fin {m} → F2) i
  have hprod : primeProd univ p = {d} := by decide
  rw [← hprod]
  intro f hf ho hc hs
  refine assemble p Q E {k} B z {a} {b}
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      apply matrix_ok
      unfold augmented combinedMatrix
      simp only [externalEntry, internalEntry, internalDiag, charBit, evalJ_spec]
      decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) ?_ hf ho hc hs
  have cover : ∀ W ∈ E.powerset, viable {a} {b} E W →
        {goal} := by
    unfold viable possible fits
    decide +kernel
  intro W hW hv u v hw
  rcases cover W hW hv with {names}
{proof}

#print axioms {name}""")


def main():
    print("""import PrimeComplete.Track2.AssignmentCoverage
import OddOrder13

namespace PrimeComplete.Track2.Coverage.Order13
open Finset
open scoped Matrix BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 16000000
""")
    template = Path(__file__).with_name("Order13Certificates.lean.in").read_text(encoding="utf8")
    print(template[template.index("private def evalJ"):template.index("private theorem short_of_powers")])
    print(template[template.index("private theorem matrix_ok"):template.index("private theorem kernel_of_left_inverse")])
    groups = defaultdict(list)
    with (ROOT / "docs/odd_index_order13.csv").open(encoding="utf8") as f:
        for i, r in enumerate(csv.DictReader(f), 1):
            if r["a"]:
                groups[int(r["D"])].append((i, r))
    assert len(groups) == 18 and sum(map(len, groups.values())) == 31
    assert sum(2**sum(d % q != 0 for q in PRIMES) for d in groups) == 164
    for d in sorted(groups):
        branch(d, groups[d])
    print("end PrimeComplete.Track2.Coverage.Order13")


if __name__ == "__main__":
    main()
