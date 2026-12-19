#!/usr/bin/env python3
"""Audit the 125 additional order-13 index-one exclusions and recover explicit
row witnesses for the quartic assignments by direct enumeration. The output is external evidence.
"""
import csv
from itertools import combinations
from math import prod
import sys

from odd_index_census import Census, indices, subsets


C = Census(13)
P = C.primes


def primes(mask):
    return tuple(P[i] for i in indices(mask))


def residue(x, q):
    return pow(x, q // 2, q) == 1


def witness(side, support, opposite, c):
    """Find a shortest inconsistent set of rows by direct multiplication."""
    qs = [q for q in primes(opposite) if q % 4 == 1]
    for size in range(1, len(qs) + 1):
        for T in combinations(qs, size):
            signs = [pow(c, q // 4, q) for q in T]
            assert all(s in (1, q-1) for q, s in zip(T, signs))
            if sum(s != 1 for s in signs) % 2 == 0:
                continue
            if all(sum(not residue(p, q) for q in T) % 2 == 0 for p in primes(support)):
                return side, T
    return None


def audit(out):
    out.writerow(("D", "test", "a", "b", "predecessor_support", "successor_support", "rows"))
    internal = external = quartic = assignments = raw = 0
    for d in range(1, C.full + 1):
        qs = tuple(indices((C.full ^ d) & ~1))
        if len(qs) > 3:
            continue
        D = prod(primes(d))
        pivots = C.pivots(d, qs)
        if len(pivots) == d.bit_count():
            if D % 4 == 3:
                if len(C.pivots(d, ())) == d.bit_count():
                    internal += 1
                    test = "internal"
                else:
                    external += 1
                    test = "combined"
                out.writerow((D, test, "", "", "", "", ""))
            continue
        if C.survives(d, qs, pivots):
            continue
        quartic += 1
        found = 0
        # Re-enumerate nontrivial squarefree successors directly.
        # Use neither the computed kernel basis nor the linear-system solver
        # to validate individual quartic witnesses.
        for bm in subsets(d):
            if not bm:
                continue
            b = prod(primes(bm))
            a = D // b
            if not all(residue(b if a % p == 0 else -a, p) for p in primes(d) if p != 2):
                continue
            if any(not residue(b, P[i]) and not residue(-a, P[i]) for i in qs):
                continue
            for w in subsets(C.full ^ d):
                raw += 1
                B = w | bm
                A = C.full ^ B
                if D % 2 and (a % 4 != 3 if B & 1 else b % 4 != 1):
                    continue
                if not all(residue(-a if B >> i & 1 else b, P[i]) for i in qs):
                    continue
                result = witness("predecessor", A, B, -a) or witness("successor", B, A, b)
                if result is None:
                    raise ValueError((D, a, b, A, B))
                side, T = result
                out.writerow((D, side, a, b, primes(A), primes(B), T))
                found += 1
        assert found > 0
        assignments += found
    counts = internal, external, quartic, raw, assignments
    assert counts == (54, 53, 18, 164, 31), counts
    print(f"Internal, combined, quartic, raw assignments, row witnesses: {counts}", file=sys.stderr)


if __name__ == "__main__":
    audit(csv.writer(sys.stdout, lineterminator="\n"))
