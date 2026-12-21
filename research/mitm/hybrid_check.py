"""Reproduce each Lean input by interleaved CRT using only Python integers.
Run with Python 3.9+ anywhere in a checkout. Diagnostics, not a proof input.
"""
from bisect import bisect_left, bisect_right
from math import isqrt, prod
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2] / "PrimeComplete" / "Mitm"
P = [p for p in range(2, 234) if all(p % q for q in range(2, isqrt(p)+1))]


def roots(primes):
    xs, mod = [0], 1
    for p in primes:
        inv = pow(mod, -1, p)
        xs = [x + mod * ((a-x)*inv % p) for x in xs for a in (0, -1)]
        mod *= p
    return xs, mod


def candidates(ps, limit):
    # m=x+A*h. For each x find all h in range by cyclic interval search.
    xs, A = roots(ps[::2])
    ys, B = roots(ps[1::2])
    inv = pow(A, -1, B)
    zs = sorted(y * inv % B for y in ys)
    zs += [z+B for z in zs]
    if not limit < A*B:
        raise ValueError("limit too large")
    for x in xs:
        off = x*inv % B
        lo = bisect_left(zs, off + int(x == 0))
        hi = bisect_right(zs, off + (limit-x)//A)
        for z in zs[lo:hi]:
            yield x + A*(z-off)


def run(s, bits):
    src = (ROOT / f"Hybrid{s}.lean").read_text()
    def data(name):
        return list(map(int, re.findall(r"\d+", src.split(f"def {name}{s} : ")[1].split(":= ")[1].split("\n")[0])))
    ps, qs = data("primes"), data("extra")
    if sorted(ps) != P[s-len(ps):s] or not set(qs) <= set(P[:s])-set(ps):
        raise ValueError("prime selection")
    M = prod(ps)
    for name, sign in [("left", -1), ("right", 1)]:
        w = data(name)
        for p, a in zip(w[::2], w[1::2]):
            if a != (M//p) * (sign*pow(M//p, -1, p) % p):
                raise ValueError("weight")
    if sorted(data("left")[::2]+data("right")[::2]) != sorted(ps):
        raise ValueError("partition")
    T = 1 << bits
    hits = list(candidates(ps, T))
    if len(set(hits)) != len(hits) or any(m*(m+1)%M or not 0 < m <= T for m in hits):
        raise ValueError("candidate")
    counts = [len(hits)]
    for q in qs:
        hits = [m for m in hits if m*(m+1)%q == 0]
        counts.append(len(hits))
    print(s, bits, len(ps), qs, counts)
    if hits:
        raise ValueError("survivor")


if __name__ == "__main__":
    for s, bits in [(35,125), (39,142), (45,162), (51,183)]:
        run(s, bits)
