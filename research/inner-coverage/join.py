"""External (not Lean) audit of RowsCover against every generated d."""
from itertools import combinations
from hashlib import sha256
from pathlib import Path
from math import prod
import re,sys
root=Path(sys.argv[1])
P=[p for p in range(2,192) if all(p%j for j in range(2,p))]
assert len(P)==43
base={prod(E)*u for t in range(5) for E in combinations(P[2:],t) for u in (1,2,3,6)}-{1}
assert len(base)==451167
edges=set()
n=0
for s in range(24,44):
    R=prod(P[:s])
    for E in combinations(P[2:s],5):
        A=prod(E)
        D=R//(2*A)
        if D%8==5 and all(pow(-3*D,(q-1)//2,q)==1 for q in E):
            edges.add(A)
            n+=1
assert n==40688 and len(edges)==39643
target=sorted(base|{A*u for A in edges for u in (1,2,3,6)})
assert len(target)==609739
manifest=root/'manifest'
assert sha256(manifest.read_bytes()).hexdigest()=='7167e9b5eed85327d576302c0165863a101281dd44030b964396b95dee44241f'
i=0
batches=0
for line in manifest.read_text().splitlines():
    name,lo,hi,nr,leaves,size,digest=line.split()
    data=(root/(name+'.lean')).read_bytes()
    assert sha256(data).hexdigest()==digest
    text=data.decode()
    blocks=text.split('def rows')[1:]
    assert len(blocks)==(int(nr)+7)//8
    for j,block in zip(range(0,int(nr),8),blocks):
        tag=name+str(j)
        start=tag+' : List Row := ['
        assert block.startswith(start)
        part,statement=block.split(']\ntheorem ',1)
        ds=list(map(int,re.findall('⟨([0-9]+),',part)))
        assert len(ds)==min(8,int(nr)-j)
        assert ds==target[i:i+len(ds)]
        assert statement.startswith('batch'+tag+' : ∀ d ∈ rows'+tag+'.map Row.d, Bounded support 25632980991 d := by')
        i+=len(ds)
        batches+=1
assert i==len(target) and batches==76435
print('Matched all',i,'parameters to',batches,'batch statements')
