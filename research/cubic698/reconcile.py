"""Compare the emitted Lean literals against the original finite census.
This extra check is independent of the Lean proofs and of generate.py.
Completeness of pairs.csv is not a premise of the Lean result.
"""
import csv, math, re, sys
from pathlib import Path
from collections import Counter
if not __debug__: raise RuntimeError("Enable assertions")
root=Path(__file__).resolve().parent
def read(name):
    with (root/name).open() as f: return list(csv.DictReader(f))
P=[p for p in range(2,42) if all(p%i for i in range(2,p))]
def split(m):
    s=set()
    for p in P:
        while m%p==0:
            m//=p
            s.add(p)
    return s,m
pairs={}
for t in read('pairs.csv'):
    k=int(t['k'])
    assert k>0
    s,m=split(k*(k+1))
    assert m==1
    pairs[k]=s
assert len(pairs)==869
branches=read('branches.csv')
expected={math.prod(p for i,p in enumerate(P) if mask>>i&1) for mask in range(1,8192)}
assert {int(r['D']) for r in branches}=={d for d in expected if d%8==5}
T={int(t['D']):t for t in read('traces.csv')}
group={}
counts=Counter()
for r in branches:
    d=int(r['D'])
    if d not in T:continue
    a,b=map(int,[T[d]['a'],T[d]['b']])
    assert a*a-d*b*b==4 and a%2 and b>0
    E={q for q in P[2:] if d%q and any((d*x*x+3)%q==0 for x in range(1,q))}
    assert E==set(map(int,r['E'].split()))
    inner=[k for k,s in pairs.items() if s<=E|{2,3}]
    K=max(inner)
    assert K==int(r['max_k'])
    hit=any(d*math.isqrt((4*k*(k+1)-3)//d)**2==4*k*(k+1)-3 for k in inner)
    label='keep' if hit else 'size' if 4*K*(K+1)-3<d else 'squarefree'
    assert label==r['cubic_test']
    counts[label]+=1
    if label!='keep':group[d]=(a,b,label=='size')
assert counts==dict(size=389,squarefree=309,keep=28)
src=Path(sys.argv[1]).read_text()
got={}
stats=Counter()
for match in re.finditer(r'⟨(\d+),(\d+),(\d+),(\d+),(\d+),(true|false)⟩',src):
    d,a,b,M,n=map(int,match.groups()[:5])
    flag=match[6]=='true'
    assert d not in got
    got[d]=(a,b,flag)
    assert split(a*a-1)[1]*M==a*a-1
    assert d*n*n+3<=M<d*(n+1)**2+3
    assert all(M%(d*i*i+3) for i in range(1,n+1))
    stats[flag,n>0]+=1
    stats['checks']+=n
assert got==group and len(got)==698 and list(got)==sorted(got)
print('Catalogue matches all 698 rejected parameters, cohorts and traces.')
print('Original groups:',counts)
print('Immediate, nonempty and trial counts:',stats)
