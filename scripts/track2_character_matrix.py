#!/usr/bin/env python3
"""Reproduce order-30 combined Legendre-matrix experiments (Python 3, stdlib).

All eliminations for a specific D are exact GF(2) rank computations. Frequencies
over the weight-conditioned 300-draw samples are not exhaustive census results.
Rows at q=2 are deliberately omitted. This is an odd-index, not all-index, filter.
"""
from itertools import combinations
from math import isqrt

KNOWN = (1, 2, 3, 5, 8, 9, 14, 15, 20, 24, 35, 80, 125, 224, 384, 440,
         539, 714, 1715, 2079, 2400, 3024, 4374, 9800, 12375, 123200,
         194480, 633555)

def first_primes(n):
    p = []
    c = 2
    while len(p) < n:
        if all(c % q for q in p if q*q <= c):
            p.append(c)
        c += 1
    return tuple(p)

def bit(a, q):
    s = pow(a % q, (q-1)//2, q)
    if s not in (1, q-1):
        raise ValueError(f"Legendre symbol zero or invalid prime: {a}, {q}")
    return int(s == q-1)

def rows(P, D):
    """Return (external, internal) row masks, columns in D order."""
    ext, inner = [], []
    D = tuple(D)
    DS = set(D)
    for q in P:
        if q == 2 or q in DS:
            continue
        bits = [bit(p, q) for p in D]
        if (bit(-1, q) + sum(bits)) % 2 == 0:
            ext.append(sum(x << j for j, x in enumerate(bits)))
    for i, q in enumerate(D):
        if q == 2:
            continue
        bits = [0 if i == j else bit(p, q) for j, p in enumerate(D)]
        bits[i] = (bit(-1, q) + sum(bits)) % 2
        inner.append(sum(x << j for j, x in enumerate(bits)))
    return ext, inner

def rank(rows_):
    pivots = {}
    for x in rows_:
        while x:
            i = x.bit_length() - 1
            if i in pivots:
                x ^= pivots[i]
            else:
                pivots[i] = x
                break
    return len(pivots)

def factor(n):
    result = {}
    q = 2
    while q*q <= n:
        while not n % q:
            result[q] = result.get(q, 0) + 1
            n //= q
        q += 1
    if n > 1:
        result[n] = result.get(n, 0) + 1
    return result

def check_known():
    count_odd = 0
    for m in KNOWN:
        a, b = factor(m), factor(m+1)
        assert not set(a) & set(b)
        P = sorted(set(a) | set(b))
        assert tuple(P) == first_primes(len(P))
        D = sorted([q for q, e in a.items() if e % 2] +
                   [q for q, e in b.items() if e % 2])
        z = sum(1 << i for i, p in enumerate(D) if b.get(p, 0) % 2)
        ext, inner = rows(P, D)
        assert all((x & z).bit_count() % 2 == 0 for x in ext+inner), m
        odd_index = isqrt(m+1)**2 != m+1
        assert odd_index == bool(z)
        count_odd += odd_index
        if odd_index:
            assert rank(ext+inner) < len(D)
    return len(KNOWN), count_odd

def samples(P):
    # Reproduce GPT-6's original JS experiment: LCG then prefix Fisher-Yates.
    seed = 282548
    def rand32():
        nonlocal seed
        seed = (1664525*seed+1013904223) & 0xffffffff
        return seed
    for d in (4,6,8,10,12,14,16,18,20,22,24,26,28,29,30):
        ext_kill = combined_kill = 0
        for _ in range(300):
            D = list(P)
            for j in range(d):
                i = j + ((rand32() * (len(P)-j)) >> 32)
                D[j], D[i] = D[i], D[j]
            ext, inner = rows(P, D[:d])
            ext_kill += rank(ext) == d
            combined_kill += rank(ext+inner) == d
        print(f"{d:2d},{ext_kill:3d},{combined_kill:3d}")

def exact_narrow(P):
    for c in (0,1,2,3):
        total = killed = 0
        for Q in combinations(P, c):
            D = [p for p in P if p not in Q]
            x, y = rows(P, D)
            killed += rank(x+y) == len(D)
            total += 1
        print(f"{len(P)-c},{total},{killed}")

if __name__ == "__main__":
    P = first_primes(30)
    assert P[-1] == 113
    print("known,odd_index", *check_known(), sep=",")
    print("weight,external_kill_of_300,combined_kill_of_300")
    samples(P)
    print("weight,exact_total,combined_kill")
    exact_narrow(P)
    print("full_D_nullity", len(P)-rank(rows(P, P)[1]), sep=",")
