#!/usr/bin/env python3
"""Untrusted generator for Lean's PellCertificate pilotRows.
Usage: python3 scripts/generate_pell_rows.py --order 6
The Lean checker, not this program, establishes coverage and soundness.
Direct continued fractions for the nonsquare d can be expensive at high order.
"""
import argparse
from math import isqrt, gcd

PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]


def pell(d):
    a0 = isqrt(d)
    assert a0 * a0 != d
    m, q, a = 0, 1, a0
    x0, x1, y0, y1 = 0, 1, 1, 0
    while True:
        x, y = a * x1 + x0, a * y1 + y0
        if x*x - d*y*y == 1:
            return x, y
        x0, x1, y0, y1 = x1, x, y1, y
        m = q*a - m
        q = (d - m*m) // q
        a = (a0 + m) // q


def rows(order):
    for r in range(1, order+1):
        s = PRIMES[:r]
        for mask in range(1, 1 << r):
            d = 1
            for i, p in enumerate(s):
                d *= p ** (1 if mask & (1 << i) else 2)
            x, y = pell(d)
            cap, c = 1, y
            for p in s:
                while c % p == 0:
                    c //= p
                    cap *= p
            assert gcd(d, c) == 1 and y == cap*c
            yield d, x, y, cap, c


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--order", type=int, default=6, choices=range(1, 14))
    args = parser.parse_args()
    print("[")
    print(",\n".join("  ⟨" + ", ".join(map(str, row)) + "⟩" for row in rows(args.order)))
    print("]")
