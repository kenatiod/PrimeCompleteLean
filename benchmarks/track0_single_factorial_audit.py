"""External exact exclusion for n>a, k>=5, product(n..n+k-1)=a!, a<2**14.
Uses the proven mathematical R13 tail bound and the necessary bit bounds.
All calculations here are integer arithmetic.  Sylvester-Schur gives k<P.
"""
from math import prod, isqrt

LIMIT = 1 << 14
primes = [True] * LIMIT
primes[:2] = [False, False]
for p in range(2, isqrt(LIMIT - 1) + 1):
    if primes[p]:
        for j in range(p*p, LIMIT, p):
            primes[j] = False

def ceil_cuberoot(n):
    lo, hi = 0, 1
    while hi**3 < n:
        hi *= 2
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**3 < n:
            lo = mid
        else:
            hi = mid
    return hi

def root_check(F, a, k, f):
    lo, hi = a, 1 << (f//k + 1)
    while hi-lo > 1:
        mid = (lo+hi)//2
        V = prod(range(mid,mid+k))
        if V < F:
            lo = mid
        elif V > F:
            hi = mid
        else:
            return mid
    return None

F, P = 1, 1
counts = dict(lengths=0, valuation=0, lower_product=0, roots=0, hits=0)
for a in range(2, LIMIT):
    F *= a
    if primes[a]:
        P = a
    v, f = a-a.bit_count(), F.bit_length()-1
    low, high = 5, P-1
    if P > 41:
        B = (67*10000*ceil_cuberoot(P*P))//(40*6931)-8
        low = max(low, v-B, f//(B+1)+1)
    if low > high:
        continue
    counts['lengths'] += high-low+1
    # n^k<=F, x<2*n, v2(N)<=k+floor(log2(x))
    # k+1+floor(f/k)>=v iff k*(k+1-v)+f>=0.
    # The feasible set is outside the open interval between real roots.
    # Find boundaries by binary search to avoid enumerating rejected k.
    def good(k): return k*(k+1-v)+f >= 0
    center = max(low, min(high, (v-1)//2))
    intervals=[]
    if good(center):
        intervals.append((low,high))
    else:
        if good(low):
            l,r=low,center
            while r-l>1:
                m=(l+r)//2
                if good(m): l=m
                else: r=m
            intervals.append((low,l))
        if good(high):
            l,r=center,high
            while r-l>1:
                m=(l+r)//2
                if good(m): r=m
                else: l=m
            intervals.append((r,high))
    for l,r in intervals:
        counts['valuation']+=r-l+1
        for k in range(l,r+1):
            if pow(a+1,k)>F:
                break
            if prod(range(a+1,a+1+k))>F:
                break
            counts['lower_product']+=1
            counts['roots']+=1
            hit=root_check(F,a,k,f)
            if hit is not None:
                counts['hits']+=1
                print('HIT',a,k,hit,flush=True)
    if a%1000==0:
        print(a,counts,flush=True)
print('FINAL',LIMIT,counts,flush=True)
