"""Generate exact Pell band certificates. Python 3.10+, no third-party modules."""
from math import isqrt, gcd, prod
from collections import Counter
import sys,json
P=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]
L={14:500000000000,16:2000000000000,19:3000000000000000,21:600000000000000000000}
H=355584333965474962616587
def kernels(n):
    if not n:
        yield 1
        return
    for d in kernels(n-1):
        yield d
        yield d*P[n-1]
def cf(d):
    root=isqrt(d)
    u,v,a=0,1,root
    x,y,c,e=root,1,1,0
    while 2*y<H or x<=H:
        z=x*x-d*y*y
        yield 2*y,(d*y-1)//(2*abs(z)),x,y,z
        u=a*v-u
        v=(d-u*u)//v
        a=(root+u)//v
        x,c=a*x+c,x
        y,e=a*y+e,y
def cover(rows,b,units):
    pos=2*L[b]
    chain=[]
    i=0
    while pos<H:
        top=pos
        while i<len(rows) and rows[i][0]<=pos:
            _,hi,x,y,z=rows[i]
            i+=1
            if hi>top and (units or z!=1):
                top=hi
                best=(x,y,z)
        if top==pos:return []
        x,y,z=best
        pos=min(top,H)
        chain.append((x,y,abs(z),pos))
    return chain
def clean(x,b):
    if x%2==0:return True
    n=x*x-1
    for p in P[:b]:
        while n%p==0:n//=p
    return n!=1
def make(d,b,rows):
    lo=2*L[b]
    pts=[x for _,_,x,y,z in rows if z==1 and lo<x<=H]
    assert all(clean(x,b) for x in pts)
    chain=cover(rows,b,False)
    if chain:
        assert not pts
        return ('single' if len(chain)==1 else 'chain'),chain,pts
    chain=cover(rows,b,True)
    return ('real' if pts else 'gap'),chain,pts
def farey(d,b):
    p,q=isqrt(d),1
    a,t=p+1,1
    y=1
    rows=[]
    while y<=H:
        assert a*q-p*t==1 and p*p<d*q*q and d*t*t<a*a
        assert t<=y<q+t
        assert a*a!=d*t*t+1 or a<=2*L[b] or H<a or clean(a,b)
        rows.append((p,q,a,t))
        y=q+t
        if (a+p)**2<d*y*y:p,q=a+p,y
        else:a,t=a+p,y
    return rows
def run():
    stats={b:Counter() for b in L}
    mod={b:prod(P[:b]) for b in L}
    out=open(sys.argv[1],'w') if len(sys.argv)>1 else None
    for d in kernels(21):
        if d==1:continue
        rows=list(cf(d))
        for b in L:
            if b!=21 and mod[b]%d:continue
            kind,c,pts=make(d,b,rows)
            t=stats[b]
            t[kind]+=1
            t['points']+=len(pts)
            if not c:
                t[kind+'_left']+=1
                c=farey(d,b)
                t['brackets']+=len(c)
                kind='farey_'+kind
            else:
                t['steps']+=len(c)
                t['longest']=max(t['longest'],len(c))
                if kind=='real' and not any(x%2 for x in pts):t['even_only']+=1
            if out:print(json.dumps([b,d,kind,c,pts]),file=out)
    for b,t in stats.items():print(b,dict(t))
if __name__=='__main__':run()
