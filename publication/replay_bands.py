from bands import *
seen={b:set() for b in L}
Q={b:prod(P[:b])**160 for b in L}
M={b:prod(P[:b]) for b in L}
f=open("rows.jsonl")
for i in range(sum((1<<r)-1 for r in L)):
    row=next(f)
    b,d,k,c,pts=json.loads(row)
    assert d>1 and M[b]%d==0 and d not in seen[b]
    seen[b].add(d)
    l=2*L[b]
    def admissible(x):
        return x%2==1 and Q[b]%(x*x-1)==0
    if not k.startswith('farey_'):
        for a,t,n,h in c:
            z=a*a-d*t*t
            assert 0<2*t<=l<h and gcd(t,a)==1 and abs(z)<=n and 2*n*h<t*d
            assert z!=1 or a<=l or h<a or not admissible(a)
            l=h
        assert l==H
    else:
        y=1
        for p,q,a,t in c:
            assert q>0 and 0<t<=y<q+t and a*q==p*t+1 and p*p<d*q*q and d*t*t<a*a
            assert a*a!=d*t*t+1 or a<=l or a>H or not admissible(a)
            y=q+t
        assert H<y
assert not f.readline()
for b,s in seen.items():
    assert len(s)==2**b-1
    print('checked',b,len(s))
