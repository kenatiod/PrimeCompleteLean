#!/usr/bin/env python3
"""Regenerate the 55 + 6 order-13 proofs from the published witness list."""
import argparse
import csv
from math import prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TARGET = ROOT / "PrimeComplete/Track2/Order13Certificates.lean"
PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
OLD = """
    (by simp only [highTwoAdicComplement, normOneOrder, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold combinedMatrix; simp only [externalEntry, internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide)
    (by apply short_of_powers; simp only [normOneOrder, evalJ_spec]; decide +kernel) hf"""
NEW = """
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by apply matrix_ok; unfold augmentedInternal; simp only [internalEntry,
          internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by simp only [internalEntry, internalDiag, charBit, evalJ_spec]; decide +kernel)
    (by decide) (by decide) (by decide)
    (by simp only [normOneOrder, evalJ_spec]; decide +kernel)
    (by simp only [charBit, evalJ_spec]; decide +kernel)
    (by decide) (by decide)
    (by simp only [signatureEligible, normOneOrder, charBit, evalJ_spec]; decide +kernel) hf"""


def bit(a, q):
    return int(q != 2 and pow(a, (q - 1) // 2, q) == q - 1)


def valuation(n):
    return (n & -n).bit_length() - 1


def vector(xs):
    return "![" + ",".join(map(str, xs)) + "]"


def inverse(rows, m):
    """Gauss-Jordan elimination with the row operations recorded as masks."""
    work = [[x, 1 << i] for i, x in enumerate(rows)]
    for j in range(m):
        k = next(i for i in range(j, len(work)) if work[i][0] >> j & 1)
        work.insert(j, work.pop(k))
        for i, row in enumerate(work):
            if i != j and row[0] >> j & 1:
                row[0] ^= work[j][0]
                row[1] ^= work[j][1]
    return [mask for _, mask in work[:m]]


def render(d, old):
    p = [q for q in PRIMES if d % q == 0]
    Q = [q for q in PRIMES[1:] if d % q]
    if prod(p) != d or d % 4 == 3 or len(Q) > 3:
        raise ValueError(d)
    m = len(p)
    caps = {q: (q - 1 + 2 * bit(d, q)) // 2 for q in Q}
    def row(q):
        return sum(bit(t, q) << j for j, t in enumerate(p))
    rows = []
    for i, q in enumerate(p):
        x = row(q) if q != 2 else 0
        rows.append(x | (((x.bit_count() + bit(-1, q)) % 2) << i))
    def kernel(x):
        return all((r & x).bit_count() % 2 == 0 for r in rows)
    vectors = [x for x in range(1, 1 << m) if kernel(x)]
    def negative(q, x):
        return (row(q) & x).bit_count() % 2
    s = min(max((valuation(caps[q]) for q in Q if negative(q, x)), default=0)
            for x in vectors)
    name = "no_branch_" + ("" if old else "signature_") + str(d)
    qs = "{" + ", ".join(map(str, Q)) + "}"
    header = f"""theorem {name} :
    ∀ {{f : Pell.Solution₁ ({d} : ℤ)}}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ ({qs} : Finset ℕ), (q : ℤ) ∣ (f^n).y) ∧
        IndexBounds.OddExternalSmooth {d} (f^n).y {qs} := by
  let p : Fin {m} → ℕ := {vector(p)}
  let Q : Finset ℕ := {qs}"""
    if old:
        k = next(k for k in range(s) if
                 sum(valuation(c) > k for c in caps.values()) < s - k)
        H = [q for q in Q if valuation(caps[q]) >= s]
        inv = inverse(rows + [row(q) for q in H], m)
        header += "\n  let H : Finset ℕ := {" + ", ".join(map(str, H)) + "}"
        domain = f"↥H ⊕ Fin {m}"
        left, right = "inr", "inl q"
        other = "".join(f"if q.1 = {q} then ({vector(x >> (m+j) & 1 for x in inv)} : Fin {m} → F2) i else "
                        for j, q in enumerate(H)) + "0"
        proof = f"certify_old p Q {s} {k} H B" + OLD
    else:
        x, = vectors
        k = (x & -x).bit_length() - 1
        inv = inverse(rows + [1 << k], m)
        v = vector(x >> i & 1 for i in range(m))
        header += f"\n  let v : Fin {m} → F2 := {v}"
        domain = f"Fin {m} ⊕ Unit"
        left, right = "inl", "inr _"
        other = f"({v} : Fin {m} → F2) i"
        q0 = next(q for q in Q if negative(q, x) and valuation(caps[q]) == s)
        def eligible(a, q):
            c = caps[q]
            return c % a == 0 and (c % 2 or bool(c % (2*a)) == bool(negative(q, x)))
        a = next(2**i for i in range(1, s+1) if not any(eligible(2**i, q) for q in Q))
        proof = f"certify_new p Q {k} B v {q0} {s} {a}" + NEW
    mat = vector(vector(x >> i & 1 for i in range(m)) for x in inv)
    return header + f"""
  let B : Matrix (Fin {m}) ({domain}) F2 :=
    fun i r => match r with
    | Sum.{left} j => ({mat} : Fin {m} → Fin {m} → F2) i j
    | Sum.{right} => {other}
  have hprod : primeProd univ p = {d} := by decide
  rw [← hprod]
  intro f hf
  exact {proof}

#print axioms {name}"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare without writing")
    args = parser.parse_args()
    with (ROOT / "docs/lehmer_signature_order13_witnesses.csv").open(encoding="utf8") as f:
        data = [(int(r["d"]), r["previous_whole_excluded"] == "True") for r in csv.DictReader(f)]
    if len(data) != 61 or len(set(d for d, _ in data)) != 61 or sum(old for _, old in data) != 55:
        raise SystemExit("Expected 55 old and six additional distinct branches")
    src = Path(__file__).with_name("Order13Certificates.lean.in").read_text(encoding="utf8")
    for flag, key in [(True, "@OLD@"), (False, "@NEW@")]:
        src = src.replace(key, "\n\n".join(render(d, old) for d, old in sorted(data) if old == flag))
    blob = src.encode("utf8")
    if args.check:
        if TARGET.read_bytes() != blob:
            raise SystemExit("Order13Certificates.lean differs from regenerated output")
        print(f"61 proofs match byte for byte ({len(blob)} bytes)")
    else:
        TARGET.write_bytes(blob)


if __name__ == "__main__":
    main()
