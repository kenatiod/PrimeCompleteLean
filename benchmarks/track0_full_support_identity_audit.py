"""Exact finite check for full-support polynomial identities, 3 <= k <= 23.

Uses the bounded signed-coefficient and moment conditions proved in
docs/TRACK0_IDENTITY_AMPLIFICATION.md. No floating-point arithmetic.
This is an external audit, not a Lean kernel certificate.
"""
from math import comb

ALLOWED = (-2, -1, 1, 2)


def audit(k):
    m = (k + 1) // 2
    r = k - m
    c = [comb(m + r - i - 1, r - i) for i in range(r)]
    suffix = [0] * (r + 1)
    for i in range(r - 1, -1, -1):
        suffix[i] = suffix[i + 1] + 2 * c[i]

    candidates = []
    hits = []

    def extend(ws, v):
        i = len(ws)
        # The next forced coefficient must have absolute value at most 2.
        if abs(v) > suffix[i] + 2:
            return
        if i == r:
            wnext = -v
            if wnext not in ALLOWED:
                return
            w = ws + [wnext]
            for j in range(r + 1, k):
                a = -sum(comb(m + j - i - 1, j - i) * w[i]
                         for i in range(j))
                if a not in ALLOWED:
                    return
                w.append(a)
            assert all(sum(a * i**j for i, a in enumerate(w)) == 0
                       for j in range(m))
            candidates.append(w)
            degree = sum(a for a in w if a > 0)
            assert degree == sum(-a for a in w if a < 0)
            if all(sum(a * i**j for i, a in enumerate(w)) == 0
                   for j in range(degree)):
                hits.append(w)
            return
        for a in ((1, 2) if i == 0 else ALLOWED):
            extend(ws + [a], v + a * c[i])

    extend([], 0)
    return candidates, hits


if __name__ == "__main__":
    for k in range(3, 24):
        candidates, hits = audit(k)
        print(k, "candidates", candidates, "identities", hits)
        if k >= 5:
            assert not hits
    assert audit(3)[1] == [[1, -2, 1]]
    assert audit(4)[1] == [[1, -1, -1, 1]]
