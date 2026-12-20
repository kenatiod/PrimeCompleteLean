"""Generate witness-free eight-entry trees from the pinned edge list and manifest."""
from pathlib import Path
from math import prod
from itertools import combinations
import sys, hashlib

def read(p, digest):
    b=Path(p).read_bytes()
    assert hashlib.sha256(b).hexdigest()==digest
    return b.decode().splitlines()
sets=read(sys.argv[1],'0f9dff40ea49f4e67fd830984e910b15c4326d881d5e833b420a44030bdfd47c')
modules=read(sys.argv[2],'7167e9b5eed85327d576302c0165863a101281dd44030b964396b95dee44241f')
pool=[p for p in range(5,192) if all(p%k for k in range(2,p))]
small=[prod(l) for n in range(5) for l in combinations(pool,n)]
large=sorted({int(row.split()[1]) for row in sets})
target=sorted({v*y for v in small+large for y in (1,2,3,6)}-{1})
assert (len(small),len(large),len(target))==(112792,39643,609739)
def tree(xs):
    if len(xs)==1:return xs[0][1]
    mid=len(xs)//2
    return f'(.fork {xs[mid-1][0]} {tree(xs[:mid])} {tree(xs[mid:])})'
head='open PrimeComplete.Track2.InnerCert\nset_option maxRecDepth 16000\nset_option maxHeartbeats 0\n'
i=before=after=count=0
nodes=[]
for entry in modules:
    name,lo,hi,n,*_=entry.split()
    n=int(n)
    ds=target[i:i+n]
    assert ds[0]==int(lo) and ds[-1]==int(hi)
    before+=n*(n+1)//2
    leaves=[]
    for j in range(0,n,8):
        batch=ds[j:j+8]
        after+=len(batch)*(len(batch)+1)//2
        leaves.append((batch[-1],f'(.leaf {batch})'))
    count+=len(leaves)
    i+=n
    tag='Tree'+name
    Path(tag+'.lean').write_text('import PrimeComplete.Track2.TargetIndex\n'+head+
        f'def {tag} : IndexTree := '+tree(leaves)+'\n')
    nodes.append((ds[-1],tag))
assert i==609739 and count==76435 and len(nodes)==725
Path('CensusTree.lean').write_text(''.join(f'import {tag}\n' for _,tag in nodes)+head+
    'def censusTree : IndexTree := '+tree(nodes)+'\n')
print(len(nodes),count,i,'successful leaf comparisons',before,after)
if len(sys.argv)>3:
    with open(sys.argv[3],'rb') as f:
        assert [int(row.split(None,1)[0]) for row in f]==target
    print('every parameter matches')
