"""Test the four-eligible-prime corollary on the reconstructed full list."""
from math import prod
from itertools import combinations
P=[i for i in range(2,192) if all(i%j for j in range(2,i))]
def strip(n):
    top=w=0
    d=1
    for p in P:
        if n%p==0:
            top=p
            w+=int(p>3)
            while n%p==0:
                n//=p
                d=d//p if d%p==0 else d*p
    return n,d,top,w
def good(q,d):
    return pow(-3*d,(q-1)//2,q)==1
expected=set()
for s in range(24,44):
    r=prod(P[1:s])
    for group in combinations(P[2:s],5):
        e=prod(group)
        d=r//e
        if d%8==5 and all(good(q,d) for q in group):expected.add((s,e))
assert sorted(expected)==sorted(tuple(map(int,line.split())) for line in open('sets'))
assert len(expected)==40688 and len({e for s,e in expected})==39643
count=0
rows=[]
for line in open('recovered'):
    d,n,k=map(int,line.split())
    t=k*(k+1)
    rest,sf,p,w=strip(t)
    assert rest==1 and sf==d and w<=5
    if w>4:continue
    count+=1
    r,D,q,_=strip(4*t-3)
    if r==1:rows.append((max(p,q),D,k))
assert count==4386 and len(rows)==425
for s in range(23,44):
    live={(d,k) for top,d,k in rows if top<=P[s-1] and sum(good(q,d) for q in P[2:s])<=4}
    if s==23:assert (25069,237) in live
    else:assert not live
print("Eligibility and five-prime partition checks passed")
