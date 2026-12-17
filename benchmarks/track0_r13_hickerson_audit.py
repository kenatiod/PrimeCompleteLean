#!/usr/bin/env python3
"""Exact external audit supporting the R13 factorial-product reduction.

This is not a Lean kernel certificate. See docs/TRACK0_R13_HICKERSON.md
for the mathematical bounds reducing the remaining search to these cases.
"""
from math import factorial

def v2_factorial(a):
    return a - a.bit_count()

def ceil_cuberoot(n):
    q = 0
    while q**3 < n:
        q += 1
    return q

def audit_bounds():
    for a in range(2, 216):
        f, v = factorial(a), v2_factorial(a)
        if a <= 124:
            assert f <= 64**v
        if a <= 42:
            assert f**5 <= 2**(22*v)
        assert f**3 <= 2**(20*v)
    lower = min(
        v2_factorial(a) - (5*ceil_cuberoot(a*a)//2 - 8)
        for a in range(43, 216)
    )
    assert lower == 15
    assert 33**16 < 2*32**16
    print("Exact factorial ratio tables: PASS; minimum high-range k =", lower)

def smooth_numbers(primes, cap):
    def visit(i, value, mask):
        if i == len(primes):
            yield value, mask
            return
        yield from visit(i+1, value, mask)
        p = primes[i]
        value *= p
        while value < cap:
            yield from visit(i+1, value, mask | (1 << i))
            value *= p
    return sorted(visit(0, 1, 0))

def audit_low():
    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]
    s = smooth_numbers(primes, 2**23)
    assert len(s) == len({n for n, _ in s}) == 66951
    i = 0
    candidates = []
    while i < len(s):
        j = i + 1
        while j < len(s) and s[j][0] == s[j-1][0] + 1:
            j += 1
        for l in range(i, j-4):
            mask = 0
            for r in range(l, j):
                n, m = s[r]
                if n == 1 or n in primes:
                    break
                mask |= m
                if r-l < 4:
                    continue
                # A nonempty bit prefix is exactly prime completeness.
                assert mask & (mask + 1), (s[l][0], n)
                pmax = primes[mask.bit_length()-1]
                missing = next(p for z, p in enumerate(primes)
                               if p <= pmax and not (mask & (1 << z)))
                candidates.append((s[l][0], n, pmax, missing))
        i = j
    assert len(candidates) == 12
    print("41-smooth integers:", len(s), "; composite intervals of length >=5:", len(candidates))
    print("start end largest_prime missing_prime")
    for row in candidates:
        print(*row)

def audit_high():
    u = 2**14
    g = [0]*u
    for p in range(2, u):
        if g[p] == 0:
            for j in range(p, u, p):
                g[j] = p
    run = longest = 0
    for n in range(2, u):
        run = run+1 if g[n] != n and g[n] <= 215 else 0
        longest = max(run, longest)
    assert longest == 13
    print("Longest 215-smooth composite run below 2^14:", longest)

if __name__ == "__main__":
    audit_bounds()
    audit_low()
    audit_high()
    print("All exact external checks passed.")
