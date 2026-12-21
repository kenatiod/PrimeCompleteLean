"""Exact CRT minima for four subsets of R13. No Lean or archive needed."""
from bisect import bisect_left
from math import prod

def sums(weights, modulus):
    result = [0]
    for w in weights:
        result += [(x+w) % modulus for x in result]
    return sorted(result)

def minimum(ps):
    M = prod(ps)
    # The p-coordinate of w is 1, all other coordinates are 0.
    ws = [(M//p)*pow(M//p,-1,p) for p in ps]
    half = len(ws)//2
    A = sums([-w for w in ws[:half]], M)
    B = sums(ws[half:], M)
    # The CRT residues are (a-b) mod M. The strict predecessor gives
    # the least positive direct difference. The smallest wrap is at a=0.
    best = M-B[-1]
    for a in A:
        i = bisect_left(B,a)
        if i:
            best = min(best,a-B[i-1])
    if not (0 < best < M and best*(best+1) % M == 0):
        raise ValueError("invalid representative")
    return best

primes = [p for p in range(2,234) if all(p%q for q in range(2,p))]
for s,lo,e in [(35,37,125),(39,41,142),(45,61,162),(51,79,183)]:
    ps = [p for p in primes[:s] if p >= lo]
    m = minimum(ps)
    print(s,lo,ps[-1],len(ps),e,m,round(m/2**e,3))
    if m <= 2**e:
        raise ValueError(s)
