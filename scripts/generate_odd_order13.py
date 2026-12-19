#!/usr/bin/env python3
"""Emit a Lean module for odd-index kernels and fixed-support row sums.
Use from repository root after building OddIndexCharacters. See the
focused workflow for the exact commands. OddAssembly checks the assignment coverage.
"""
import csv
from ast import literal_eval
from pathlib import Path

from generate_order13_certificates import PRIMES, ROOT, bit, inverse, vector


def finset(values):
    return "{" + ", ".join(map(str, values)) + "}" if values else "∅"


def helpers():
    template = Path(__file__).with_name("Order13Certificates.lean.in").read_text(encoding="utf8")
    # Share the checked evaluator and elementary matrix identities.
    print("import PrimeComplete.Track2.OddIndexCharacters")
    print("namespace PrimeComplete.Track2.OddOrder13")
    print("open Finset\nopen scoped Matrix BigOperators")
    print("set_option maxRecDepth 10000\nset_option maxHeartbeats 12000000")
    print(template[template.index("private def evalJ"):template.index("private theorem short_of_powers")])
    print(template[template.index("private theorem matrix_ok"):template.index("private theorem certify_old")])
    print("""
private theorem exclude {m : ℕ} (p : Fin m → ℕ) (Q H : Finset ℕ)
    (B : Matrix (Fin m) (↥H ⊕ Fin m) F2)
    (he : highTwoAdicComplement p Q 1 = H)
    (hp : ∀ i, (p i).Prime)
    (hi : ∀ i j, p i = p j → i = j)
    (hq : ∀ q : ↥Q, q.1.Prime)
    (hd : ∀ q : ↥Q, ∀ i, q.1 ≠ p i)
    (hl : ∀ i j, (B * combinedMatrix p H) i j = (1 : Matrix (Fin m) (Fin m) F2) i j)
    {f : Pell.Solution₁ (primeProd univ p)} (hf : Pell.IsFundamental f)
    {n : ℕ} (hn : Odd n) (hx : Odd (f^n).x)
    (hc : ∀ q ∈ Q, (q : ℤ) ∣ (f^n).y) : False := by
  subst H
  exact no_odd_index_of_trivial_kernel p Q hp (fun {i j} h => hi i j h)
    (fun q h => hq ⟨q,h⟩) (fun q h i => hd ⟨q,h⟩ i)
    (kernel_of_left_inverse _ B hl) hf hn hx hc
""")


def rank_proof(d, internal):
    p = [q for q in PRIMES if d % q == 0]
    Q = [] if internal else [q for q in PRIMES[1:] if d % q]
    H = [q for q in Q if (q - 1 + 2 * bit(d, q)) % 4 == 0]
    m = len(p)
    def row(q):
        return sum(bit(t, q) << j for j, t in enumerate(p))
    rows = []
    for i, q in enumerate(p):
        x = row(q)
        rows.append(x | (((x.bit_count() + bit(-1, q)) % 2) << i))
    inv = inverse(rows + [row(q) for q in H], m)
    mat = vector(vector(x >> i & 1 for i in range(m)) for x in inv)
    extra = "".join(f"if q.1 = {q} then ({vector(x >> (m+j) & 1 for x in inv)} : Fin {m} → F2) i else "
                    for j, q in enumerate(H)) + "0"
    name = f"no_odd_{d}"
    premise = "" if internal else f" → (∀ q ∈ ({finset(Q)} : Finset ℕ), (q : ℤ) ∣ (f^n).y)"
    coverage = "(by simp [Q])" if internal else "hc"
    intro = "" if internal else " hc"
    print(f"""
theorem {name} :
    ∀ {{f : Pell.Solution₁ ({d} : ℤ)}}, Pell.IsFundamental f →
      ∀ {{n : ℕ}}, Odd n → Odd (f^n).x{premise} → False := by
  let p : Fin {m} → ℕ := {vector(p)}
  let Q : Finset ℕ := {finset(Q)}
  let H : Finset ℕ := {finset(H)}
  let B : Matrix (Fin {m}) (↥H ⊕ Fin {m}) F2 :=
    fun i r => match r with
    | Sum.inr j => ({mat} : Fin {m} → Fin {m} → F2) i j
    | Sum.inl q => {extra}
  have hprod : primeProd univ p = {d} := by decide
  rw [← hprod]
  intro f hf n hn hx{intro}
  exact exclude p Q H B
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    hf hn hx {coverage}

#print axioms {name}""")


def support_proof(r, i):
    left = r["test"] == "predecessor"
    S = finset(literal_eval(r[r["test"] + "_support"]))
    T = finset(literal_eval(r["rows"]))
    c = -int(r["a"]) if left else int(r["b"])
    name = f"no_support_{r['D']}_{i}"
    print(f"""
theorem {name} (v : ℕ) (hv : v ≠ 0)
    (hs : v.primeFactors ⊆ ({S} : Finset ℕ))
    (hc : ∀ q ∈ ({T} : Finset ℕ), (q : ℤ) ∣ ({c} : ℤ) * (v : ℤ)^2 - 1) :
    False := by
  refine Simultaneous.no_solution_of_row_sum {S} {T} ({c})
    (by decide) (by decide) (by decide) ?_ (by decide +kernel)
    v v.factorization (Simultaneous.supported_product _ v hv hs) ?_
  · simp only [charBit, evalJ_spec]
    decide +kernel
  · intro q hq
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hc q hq)
    push_cast at h ⊢
    exact sub_eq_zero.mp h

#print axioms {name}""")


def main():
    helpers()
    with (ROOT / "docs/odd_index_order13.csv").open(encoding="utf8") as stream:
        for i, r in enumerate(csv.DictReader(stream), 1):
            if r["test"] in ("internal", "combined"):
                rank_proof(int(r["D"]), r["test"] == "internal")
            else:
                support_proof(r, i)
    from order13_partition import partition
    for d in sorted(partition()["baseline"]):
        rank_proof(d, False)
    print("end PrimeComplete.Track2.OddOrder13")


if __name__ == "__main__":
    main()
