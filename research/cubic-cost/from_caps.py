"""Recover all surviving bases and powers using only d and the witness smooth cap."""
from math import gcd,isqrt,prod
P=[i for i in range(2,192) if all(i%j for j in range(2,i))]
R=prod(P)
def candidates(d,B):
    budget=5-sum(d%p==0 for p in P[2:])
    assert budget>=0 and B%2==0
    B//=2
    divs=[(2,budget)]
    for p in P:
        if B==1:break
        old=len(divs)
        power=1
        cost=int(p>3 and d%p!=0)
        while B%p==0:
            B//=p
            power*=p
            for i in range(old):
                z,b=divs[i]
                if b>=cost:divs.append((z*power,b-cost))
    assert B==1
    return divs
def allowed(d,y):
    n=y
    g=gcd(n,R)
    while g>1:
        n//=g
        g=gcd(n,g)
    return n==1 and sum(d%p==0 or y%p==0 for p in P[2:])<=5
trials=bases=0
hits=[]
for line in open('newrows'):
    d,_,_,_,B,_,_,valid,count=map(int,line.split())
    divs=candidates(d,B)
    assert len(divs)==count
    trials+=count
    passed=0
    for z,_ in divs:
        W=d*z*z+1
        x=isqrt(W)
        if x*x!=W:continue
        assert x%2 and allowed(d,z)
        passed+=1
        last,y=0,z
        for n in range(1,97):
            if allowed(d,y):
                N=d*y*y+1
                X=isqrt(N)
                assert X*X==N and X%2
                hits.append((d,n,(X-1)//2))
            last,y=y,2*x*y-last
    assert passed==valid
    bases+=passed
assert len(hits)==len(set(k for _,_,k in hits))==8580
print('trials, bases, hits, max k',trials,bases,len(hits),max(k for _,_,k in hits))
with open('recovered','w') as out:
    for row in sorted(hits):print(*row,file=out)
