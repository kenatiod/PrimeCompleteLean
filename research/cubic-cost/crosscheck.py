from itertools import combinations
from math import prod,isqrt
from hashlib import sha256
from collections import Counter
import sys
P=[n for n in range(2,192) if all(n%i for i in range(2,isqrt(n)+1))]
def digest(rows):
 return sha256(''.join(str(k)+'\n' for k in sorted(rows)).encode()).hexdigest()
def parameters():
 pool={prod(t)*b:'A' for r in range(5) for t in combinations(P[2:],r) for b in (1,2,3,6)}
 del pool[1]
 assert len(pool)==451167
 count=0
 for s in range(24,44):
  R=prod(P[1:s])
  for T in combinations(P[2:s],5):
   E=prod(T)
   D=R//E
   if D%8==5 and all(pow(-3*D,(q-1)//2,q)==1 for q in T):
    count+=1
    for b in (1,2,3,6):pool[E*b]='B'
 assert count==40688 and len(pool)==609739
 with open('parameters','w') as f:
  for d in sorted(pool):print(d,pool[d],file=f)
if __name__=='__main__' and sys.argv[1]=='generate':parameters()
def T(x,n):
 a,b=1,x
 for _ in range(n):a,b=b,2*x*b-a
 return a
def compare(old,new):
 pool={int(d):tag for d,tag in map(str.split,open('parameters'))}
 data={};out={};counts=Counter();conversions=Counter()
 for line in open(old):
  d,n,k=map(int,line.split())
  assert k not in data
  data[k]=(d,n)
 for line in open(new):
  k,d,n,tag=line.split();k,d,n=map(int,(k,d,n))
  assert k not in out and pool[d]==tag and data[k][0]==d
  lo,hi=1,2*k+1
  while hi-lo>1:
   mid=(hi+lo)//2
   if T(mid,n)<2*k+1:lo=mid
   else:hi=mid
  x=hi
  assert T(x,n)==2*k+1 and x*x-1==d*isqrt((x*x-1)//d)**2
  ratio=1 if x%2 else 2
  assert data[k][1]*ratio==n
  out[k]=(d,n)
  counts[n]+=1
  conversions[ratio]+=1
 assert data.keys()==out.keys() and len(out)==8580
 assert digest(data)==digest(out)=='483633fa1cd94a79d6beadcacfc549c5a593bcc96a29b89b9f371d8af465ea59'
 print('rows, distinct d, largest start, ordinary (d,n)',len(out),len({d for d,n in out.values()}),max(out),out[max(out)])
 print('ordinary powers',sorted(counts.items()),'ratios',conversions)
 print('normalized',sorted(Counter(n for d,n in data.values()).items()))
 print('sha256',digest(out))
 if len(sys.argv)>4:
  import zipfile
  with zipfile.ZipFile(sys.argv[4]) as z:
   archive={}
   for line in z.read('pell_hits_1_43_cap44.csv').splitlines()[1:]:
    _,_,s,k,d,n,w=map(int,line.split(b',')[:7])
    if s<=43 and d in pool and w-1-int(k*(k+1)%3==0)<=5:
     assert k not in archive
     archive[k]=(d,n)
   assert archive==out
   print('archive matched all ordinary triples')
if __name__=='__main__' and sys.argv[1]=='compare':compare(sys.argv[2],sys.argv[3])
