#!/usr/bin/env python3
"""Necessary tests at original index 1. Counts are external to Lean."""
import argparse
import csv
import itertools
import math
import sys

from lehmer_coverage_census import MatrixCensus, add_row, factor, fundamental, KNOWN


def indices(mask):
    while mask:
        x = mask & -mask
        yield x.bit_length() - 1
        mask ^= x


def subsets(mask):
    s = mask
    while True:
        yield s
        if not s:
            break
        s = (s - 1) & mask


def kernel_vectors(pivots, mask):
    free = mask ^ sum(1 << i for i in pivots)
    if not free:
        return
    ordered = sorted(pivots.items())
    for x in subsets(free):
        if x:
            for i, row in ordered:
                if (x & row).bit_count() % 2:
                    x |= 1 << i
            yield x


class Census(MatrixCensus):
    def __init__(self, r):
        super().__init__(r)
        self.minus = sum(1 << i for i, x in enumerate(self.neg) if x)
        self.quartic = sum(1 << i for i, q in enumerate(self.primes) if q % 4 == 1)

    def pivots(self, d, qs):
        piv = {}
        for i in indices(d & ~1):
            x = self.symbol[i] & d
            add_row(piv, x | (((self.neg[i] + x.bit_count()) % 2) << i))
        for i in qs:
            x = self.symbol[i] & d
            if (x.bit_count() + self.neg[i]) % 2 == 0:
                add_row(piv, x)
        return piv

    def side(self, support, squarefree, opposite, minus):
        c = -squarefree if minus else squarefree
        piv = {}
        for i in indices(opposite & self.quartic):
            q = self.primes[i]
            sign = pow(c, q // 4, q)
            if sign not in (1, q-1):
                raise ValueError("Quadratic test should already have passed")
            row = self.symbol[i] & support
            # Constant term below all variable columns in the pivot order.
            add_row(piv, (row << 1) | int(sign != 1))
            if 0 in piv:
                return False
        return True

    def survives(self, d, qs, piv):
        for b in kernel_vectors(piv, d):
            a = d ^ b
            ap = math.prod(self.primes[i] for i in indices(a))
            bp = math.prod(self.primes[i] for i in indices(b))
            for w in subsets(self.full ^ d):
                B = b | w
                A = self.full ^ B
                # A missing 2 has even positive exponent. Only the primes
                # of odd exponent affect the opposite odd number mod 4.
                if not d & 1 and ((self.minus & (a if B & 1 else b)).bit_count() % 2 != B & 1):
                    continue
                if any(((self.symbol[i] & a).bit_count() + self.neg[i]) % 2
                       if B >> i & 1 else (self.symbol[i] & b).bit_count() % 2
                       for i in qs):
                    continue
                if self.side(A, ap, B, True) and self.side(B, bp, A, False):
                    return True
        return False

    def census(self):
        total = previous = odd = both = 0
        for k in range(4):
            for qs in itertools.combinations(range(1, len(self.primes)), k):
                R = self.full ^ 1 ^ sum(1 << i for i in qs)
                for d in (R, R | 1):
                    if not d:
                        continue
                    total += 1
                    piv = self.pivots(d, qs)
                    unknown = not d & 1 and (self.minus & d).bit_count() % 2
                    possible = len(piv) < d.bit_count()
                    previous += bool(unknown or possible)
                    odd += possible
                    both += possible and self.survives(d, qs, piv)
        return total, previous, odd, both


def check():
    for m in KNOWN:
        fs = factor(m*(m+1))
        D = math.prod(p for p, e in fs.items() if e % 2)
        C = Census(len(fs))
        d = sum(1 << i for i, p in enumerate(C.primes) if D % p == 0)
        qs = tuple(indices(C.full ^ d))
        qs = tuple(i for i in qs if i)
        A = sum(1 << i for i, p in enumerate(C.primes) if m % p == 0)
        B = C.full ^ A
        a = math.prod(C.primes[i] for i in indices(A & d))
        assert C.side(A, a, B, True) and C.side(B, D // a, A, False)
        f, g = fundamental(D)
        x, y, n = f, g, 1
        while x < 2*m+1:
            x, y, n = f*x + D*g*y, f*y + g*x, n+1
        assert x == 2*m+1
        if n % 2:
            assert f % 2 and C.survives(d, qs, C.pivots(d, qs)), m


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--orders", type=int, nargs="+", default=[13, 20, 30, 40])
    args = parser.parse_args()
    if min(args.orders) < 5:
        parser.error("use orders >= 5 so every narrow branch has D > 1")
    check()
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(("order", "branches", "baseline", "odd_index", "both"))
    for r in args.orders:
        out.writerow((r, *Census(r).census()))
        sys.stdout.flush()
