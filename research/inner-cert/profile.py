"""Compute full unpruned walk counts and compare rank and power routes."""
from collections import Counter
from math import gcd,isqrt,prod
import sys
from bench import primes
R = prod(primes)
C = Counter()
hits=[]
bases={}
for line in open(sys.argv[1]):
    d,period,xb,yb,B,even,smooth,valid,budget=map(int,line.split())
    C['rows']+=1
    v=(B&-B).bit_length()-1
    assert v>0 and even%v==0
    leaves=even//v*(v+1)
    C['leaves']+=leaves
    C['max_leaves']=max(C['max_leaves'],leaves)
    if not valid:continue
    assert smooth and d not in bases
    x=isqrt(d*B*B+1)
    assert x*x==d*B*B+1 and x%2
    bases[d]=(x,B)
assert len(bases)==8015
for d,(x,y) in bases.items():
    ranks={}
    for p in primes[1:]:
        if d%p==0:continue
        a,b=0,y%p
        for i in range(1,97):
            if not b:break
            a,b=b,(2*x*b-a)%p
        assert b==0
        ranks[p]=i
    S=set(ranks.values())|{1}
    for n in S:
        C['rank']+=1
        if any(n%i==0 and i not in S for i in range(2,n)):continue
        C['divisors']+=1
        if sum(d%p==0 or n%ranks[p]==0 for p in primes[2:])>5:continue
        C['support']+=1
        a,b=0,y
        for _ in range(1,n):a,b=b,2*x*b-a
        t=b
        while (g:=gcd(t,R))>1:t//=g
        if t!=1:continue
        X=isqrt(1+d*b*b)
        assert X*X==1+d*b*b and X%2
        hits.append((d,n,X//2))
assert sorted(hits)==sorted(tuple(map(int,line.split())) for line in open(sys.argv[2]))
print(C,len(hits),max(k for _,_,k in hits))
