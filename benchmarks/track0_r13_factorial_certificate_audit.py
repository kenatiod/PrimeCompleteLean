#!/usr/bin/env python3
"""Independently reconstruct and check the finite R13 factorial witnesses.

All arithmetic is exact. No numerical result from this script is trusted
by the Lean proof: each row and each rejecting branch is checked in Lean.
Run from the repository root.
"""
from math import prod
from pathlib import Path
import re

LIMIT = 216
roots = []
rows = []
counts = [0, 0, 0, 0]
F, q = 1, 1

def block(n, k):
    return prod(range(n, n + k))

for a in range(2, LIMIT):
    F *= a
    while q**3 < a*a:
        q += 1
    v, f, B = a-a.bit_count(), F.bit_length()-1, 5*q//2
    rows.append((a, q, v, f, F))
    for k in range(5, a):
        if a >= 43 and (k+B < v or k*(B+1) <= f):
            counts[0] += 1
            continue
        if k*(k+1)+f < k*v:
            counts[1] += 1
            continue
        if F < block(a+1, k):
            counts[2] += 1
            continue
        lo, hi = a, 1 << (f//k+1)
        while hi-lo > 1:
            mid = (lo+hi)//2
            if block(mid, k) < F:
                lo = mid
            else:
                hi = mid
        assert block(lo, k) < F < block(lo+1, k), (a,k,lo)
        roots.append((a,k,lo))
        counts[3] += 1

data = Path("PrimeComplete/Track0/R13FactorialCertificates.lean").read_text()
pattern = r"private theorem row(\d+) : FactorialFiniteRow (\d+) (\d+) (\d+) (\d+) (\d+) := by decide \+kernel"
actual = [tuple(map(int, match[1:])) for match in re.findall(pattern, data)]
assert actual == rows, "certificate rows differ"
assert all(int(name) == int(a) for name,a,*_ in re.findall(pattern,data))
finite = Path("PrimeComplete/Track0/R13FactorialFinite.lean").read_text()
table = finite.split("def factorialRootWitness",1)[1].split("def FactorialRowReject",1)[0]
actual_roots = [tuple(map(int, match)) for match in
                re.findall(r"\| (\d+), (\d+) => (\d+)", table)]
assert actual_roots == roots, "root witness table differs"
print("rows:",len(rows))
print("lengths:",sum(counts))
print("R13 bit bound, quadratic bit bound, lower product, root brackets:",counts)
print("All witness data match.")
