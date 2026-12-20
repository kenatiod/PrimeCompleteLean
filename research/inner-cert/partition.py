"""Partition the census in increasing d, allowing isolated expensive rows."""
import sys
from hashlib import sha256
from pathlib import Path
from collections import Counter
from math import factorial,gcd
from bench import emit,row
root=Path(sys.argv[3])
root.mkdir(exist_ok=False)
fac=factorial(191)
batch=[]
size=0
leaves=0
counts=Counter()
def flush():
    global batch,size,leaves
    if not batch:return
    name='Inner%05d'%counts['files']
    import os
    old=os.getcwd()
    os.chdir(root)
    try:emit(name,batch)
    finally:os.chdir(old)
    f=root/(name+'.lean')
    code=f.read_text().replace('open PrimeComplete.Track2.InnerCert',
         'namespace '+name+'\nopen PrimeComplete.Track2.InnerCert',1)
    f.write_text(code+'end '+name+'\n')
    digest=sha256(f.read_bytes()).hexdigest()
    print(name,first,last,len(batch),leaves,size,digest,file=index)
    counts['files']+=1
    counts['rows']+=len(batch)
    counts['leaves']+=leaves
    counts['bases']+=sum(r[2] for r in batch)
    counts['bytes']+=f.stat().st_size
    batch=[]
    size=leaves=0
with open(root/'manifest','w') as index,open(sys.argv[1]) as data,open(sys.argv[2]) as witnesses:
    last=0
    for line,w in zip(data,witnesses,strict=True):
        d,_,_,_,cap,_,sol,_,_=map(int,line.split())
        D,x,y,B=map(int,w.split())
        assert D==d and last<d and cap==B
        assert x>1 and x%2==1 and x*x==d*y*y+1 and y>0 and gcd(y//B,fac)==1
        r=row(d,x,y,B)
        assert r[2]==sol
        if len(batch)>=1024 or size+len(w)>1800000 or leaves+r[1]>90000:
            flush()
        if not batch:first=d
        batch.append(r)
        last=d
        size+=len(w)
        leaves+=r[1]
    flush()
print(counts)
assert (counts['rows'],counts['leaves'],counts['bases'])==(609739,54927251,13572)
