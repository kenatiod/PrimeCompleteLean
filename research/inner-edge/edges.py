"""Exact simultaneous tests over tails (s,r,t) with r<t the two largest omissions."""
from itertools import combinations
from math import prod,comb
from pathlib import Path
import sys
from collections import Counter
P=[q for q in range(2,192) if all(q%i for i in range(2,q))]
Q=P[2:]
def neg(a,q):
    v=pow(a,(q-1)//2,q)
    assert v in (1,q-1)
    return int(v!=1)
def bits(pred):
    return sum(1<<i for i,(s,r,t,B) in enumerate(tails) if pred(s,r,t,B))
tails=[(s,r,t,prod(P[1:s])//(r*t)) for s in range(24,44)
       for r,t in combinations(P[5:s],2)]
F=Q[:-2]
valid={q:bits(lambda s,r,t,B:q<r) for q in F}
low={q:bits(lambda s,r,t,B:q<r and neg(-3*(B//q),q)) for q in F}
def symbol_masks(den):
    return ({q:bits(lambda s,r,t,B:q<r and neg(q,den(r,t))) for q in F},
            bits(lambda s,r,t,B:neg(-3*B,den(r,t))))
R,rr=symbol_masks(lambda r,t:r)
T,tt=symbol_masks(lambda r,t:t)
mod={i:bits(lambda s,r,t,B:B%8==(5*i)%8) for i in (1,3,5,7)}
out=set()
stats=Counter()
before=0
for a,b,c in combinations(F,3):
    A=a*b*c
    M=valid[c]
    before+=M.bit_count()
    M &= mod[A%8]
    stats['mod8']+=M.bit_count()
    for q in (a,b,c):
        M &= low[q] if neg(A//q,q) else ~low[q]
    stats['small']+=M.bit_count()
    M &= ~(R[a]^R[b]^R[c]^rr)
    stats['four']+=M.bit_count()
    M &= ~(T[a]^T[b]^T[c]^tt)
    stats['five']+=M.bit_count()
    while M:
        i=(M&-M).bit_length()-1
        s,r,t,B=tails[i]
        D=B//A
        assert B==A*D and D%8==5
        assert all(neg(D,q)==neg(-3,q) for q in (a,b,c,r,t))
        out.add((s,A*r*t))
        M &= M-1
gold=[tuple(map(int,line.split())) for line in Path(sys.argv[1]).read_text().splitlines()]
assert len(out)==len(gold)==40688 and out==set(gold)
assert before==comb(42,6)-comb(22,6)
print('triples, tails, before:',comb(len(F),3),len(tails),before)
print(stats)
print('distinct',len({e for _,e in out}))
