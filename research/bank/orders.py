"""Orders 14 through 25. Python 3.11+, no archive or network.
External premise: Luca and Najman, Corollaries 5-6 (bound M).
Optional argument: path to Najman's odd solutions, one x per line.
"""
import sys
from math import prod, gcd, factorial
from fractions import Fraction
from pathlib import Path

P = [p for p in range(2, 98) if all(p % q for q in range(2, p))]
M = 9591468737351909375
COUNTS = [12011730,511138,19288,657,21,1,0,0,0,0,0,0]
MAXIMA = [421138799639,1109496723125,1453579866024,20628591204480,
          31887350832896,12820120234375,119089041053696,2286831727304144,
          M,17451620110781856,166055401586083680,49956990469100000]

def require(ok, detail):
    if not ok:
        raise ValueError(detail)

def strip(n, r):
    while (d := gcd(n, r)) > 1:
        n //= d
    return n

def verify_table(path):
    # For x odd, x^2 - 1 = 4m(m+1). Retain only x > 1.
    best = dict.fromkeys(P, 0)
    seen = set()
    for line in Path(path).read_text().splitlines():
        if not line.strip():
            continue
        x = int(line)
        require(x % 2 and x > 1 and x not in seen, x)
        seen.add(x)
        m = (x-1)//2
        v = m*(m+1)
        for p in P:
            while v % p == 0:
                v //= p
            if v == 1:
                best[p] = max(best[p], m)
                break
        require(v == 1, x)
    require(max(seen) == 2*M+1, 'maximum')
    require(list(best.values())[13:] == MAXIMA, 'per-prime maxima')
    print('Odd table checked:', len(seen))

def verify_envelope():
    # Exact certificate. t/1000 < p^(2/3), then a positive Taylor
    # partial sum below exp(67t/20000 - 27/2) already exceeds m.
    for p,m in zip(P[13:], MAXIMA, strict=True):
        n = m*(m+1)
        require(n % p == 0 and strip(n, prod(q for q in P if q <= p)) == 1, p)
        t = max(i for i in range(22000) if i**3 < p*p*10**9)
        b = Fraction(67*t,20000)-Fraction(27,2)
        require(b > 0 and sum(b**i/factorial(i) for i in range(121)) > m, p)
        print('envelope', p, m, t)

def coverage():
    residues, R = [0], 1
    for s,p in enumerate(P,1):
        inv = pow(R, -1, p)
        residues = [a+R*((b-a)*inv % p) for a in residues for b in [0,-1]]
        R *= p
        if s == 14:
            break
    require(len(set(residues)) == 2**14, 'CRT')
    # Every larger order must cover the first fourteen primes too.
    # Count each occurrence and test smoothness before extending.
    counts = [0]*12
    for a in residues:
        for m in range(a or R, M+1, R):
            n = m*(m+1)
            rest = strip(n, R)
            for i in range(12):
                if i:
                    q = P[13+i]
                    if rest % q:
                        break
                    while rest % q == 0:
                        rest //= q
                counts[i] += 1
                require(rest != 1, ('prime-complete',14+i,m))
    require(counts == COUNTS, counts)
    print('Coverage counts',counts,'complete hits 0')

if __name__ == '__main__':
    if len(sys.argv) == 2:
        verify_table(sys.argv[1])
    verify_envelope()
    coverage()
