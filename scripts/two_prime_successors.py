"""Run in a scratch directory. Recreates partitions.csv and branches.csv.
No dependency on the general exponent sieve. Keep Python assertions enabled.
"""
from itertools import combinations,product
from math import gcd,prod,isqrt
from functools import lru_cache
import csv
P=(2,3,5,7,11,13,17,19,23,29,31,37)
def prime(n):
 return n>1 and all(n%i for i in range(2,isqrt(n)+1))
Q=[r for r in range(3,1200,2) if prime(r)]
def lattice(p,q,R):
 A,B,C=1,0,1
 for r in R:
  u=pow(p,A,r)
  v=pow(p,B,r)*pow(q,C,r)%r
  powers={1:0}
  x=u
  while x!=1:
   powers[x]=len(powers)
   x=x*u%r
  j=1
  while pow(v,-j,r) not in powers:j+=1
  width=len(powers)*A
  A,B,C=width,(B*j+A*powers[pow(v,-j,r)])%width,C*j
 return A,B,C
@lru_cache(None)
def roots(r,k):
 g=next(i for i in range(2,r) if pow(i,k,r)==1)
 return [pow(g,j,r) for j in range(k)]
def character(x,r,k):
 return roots(r,k).index(pow(x,(r-1)//k,r))
def separate(S,V):
 # Find a short product of characters trivial on S and nontrivial on the target.
 for k in (2,3):
  U=[r for r in V if (r-1)%k==0]
  D={r:[character(z,r,k) for z in S+[V[r]]] for r in U}
  for n in range(1,len(U)+1):
   for M in combinations(U,n):
    for tail in product(range(1,k),repeat=n-1):
     W=(1,)+tail
     if all(sum(w*D[r][j] for w,r in zip(W,M))%k==0 for j in range(len(S))) and sum(w*D[r][-1] for w,r in zip(W,M))%k:
      return k,' '.join(str(r) for r in M),''.join(map(str,W))
def try_branch(p,q,R,T,h,aux,i,j):
 A,B,C=T
 a=(A*i+B*j)//2;b=C*j//2
 def x(r):return pow(p,a,r)*pow(q,b,r)%r
 for r in aux:
  if (x(r)**2-1)%r==0:return [0,1,0,str(r),'']
 for c in (1,-1):
  S=[r for r in R if r!=2 and (x(r)+c)%r==0]
  V={r:(x(r)+c)%r for r in R+list(aux) if r!=2 and r not in S}
  V.update({p:c%p,q:c%q})
  D=1
  if p!=2:
   for m in (16,8,4):
    if pow(p,A*h,m)==pow(p,B*h,m)*pow(q,C*h,m)%m==1 and (x(m)+c)%m:
     D=gcd(m,x(m)+c)
     break
   if D==1:S.append(2)
   else:V={r:v*pow(D,-1,r)%r for r,v in V.items()}
  w=separate(S,V)
  if w:return [c,D,*w]
def solve(s,p,q):
 y=P[s-1];R=[r for r in P[:s] if r not in (p,q)]
 T=lattice(p,q,R);A,B,C=T
 assert gcd(*T)%2==0
 g=gcd(p**A-1,p**B*q**C-1)
 for r in R:
  while g%r==0:g//=r
 w=next((r for r in Q if r>y and g%r==0),0)
 assert bool(w)==(g>1)
 for h in range(1,5):
  candidates=[r for r in Q if y<r<=199 and pow(p,A*h,r)==pow(p,B*h,r)*pow(q,C*h,r)%r==1]
  for n in range(min(2,len(candidates))+1):
   for aux in combinations(candidates,n):
    cert=[]
    for i,j in product(range(2*h),repeat=2):
     proof=try_branch(p,q,R,T,h,aux,i,j)
     if not proof:break
     cert.append([s,p,q,i,j,*proof])
    else:return [s,p,q,A,B,C,gcd(*T),w,h,' '.join(map(str,aux))],cert
 raise AssertionError((s,p,q))
if __name__=='__main__':
 with open('partitions.csv','w') as f,open('branches.csv','w') as g:
  u=csv.writer(f);v=csv.writer(g)
  u.writerow('s p q A B C d forced h auxiliary'.split())
  v.writerow('s p q i j sign stripped_power k moduli weights'.split())
  for s in range(9,13):
   for p,q in combinations(P[:s],2):
    row,proof=solve(s,p,q)
    u.writerow(row);v.writerows(proof)
    if row[-2]>1:print(row)

# Independent checks of the two CSV files.
"""Independent checker. No imports from the search, no archive, Python 3.9+."""
import csv,itertools,math,collections
assert __debug__
def prime(t):
 return t>=2 and all(t%i for i in range(2,math.isqrt(t)+1))
P=[i for i in range(2,38) if prime(i)]
def factors(n):
 for i in range(2,n+1):
  if n%i==0 and prime(i):yield i
def validate(p,q,R,A,B,C):
 # Directly verify a triangular kernel using the combined radical.
 N=math.prod(R)
 assert A>0 and 0<=B<A and C>0
 H=set();v=1
 while v not in H:
  H.add(v);v=(v*p)%N
 assert len(H)==A and v==1
 assert pow(p,B,N)*pow(q,C,N)%N==1
 assert all(pow(q,C//l,N) not in H for l in factors(C))
 assert math.gcd(A,B,C)%2==0
def check_branch(row,p,q,s,R,A,B,C,h,aux):
 i,j,c,D,k=map(int,row[3:8])
 M=list(map(int,row[8].split()))
 weights=list(map(int,row[9]))
 assert 0<=i<2*h and 0<=j<2*h
 def X(r):
  if r in (p,q):return 0
  assert pow(p,h*A,r)==1 and pow(p,h*B,r)*pow(q,h*C,r)%r==1
  return (pow(p,(A*i+B*j)//2,r)*pow(q,C*j//2,r))%r
 if k==0:
  assert c==0 and len(M)==1 and M[0] in aux and (X(M[0])**2-1)%M[0]==0
  return
 assert c in (-1,1) and k in (2,3) and D in (1,2,4,8)
 # D is removed only when its exact valuation is proved.
 if D>1:assert p!=2 and (X(2*D)+c)%(2*D)==D
 S=[r for r in R if (r==2 and D==1) or (r!=2 and (X(r)+c)%r==0)]
 assert M and len(set(M))==len(M)==len(weights)
 assert all(r in P[:s]+aux and (r-1)%k==0 and r not in S for r in M)
 # Check all possible exponent residues directly, without the supplied weights.
 targets=[(X(r)+c)*pow(D,-1,r)%r for r in M]
 assert all(targets)
 def test(v):return tuple(pow(x,(r-1)//k,r) for x,r in zip(v,M))
 target=test(targets)
 states={tuple(1 for _ in M)}
 for f in S:
  states={tuple(a*pow(f,e*((r-1)//k),r)%r for a,r in zip(u,M)) for e in range(k) for u in states}
 assert target not in states
 # Also validate the explicit separating character.
 def value(vec):
  acc=0
  for r,w,z in zip(M,weights,test(vec)):
   g=next(x for x in range(2,r) if x**k%r==1)
   acc+=w*next(e for e in range(k) if g**e%r==z)
  return acc%k
 assert all(value([f]*len(M))==0 for f in S)
 assert value(targets)!=0
def main():
 rows=list(csv.reader(open('partitions.csv')))[1:]
 certificates=list(csv.reader(open('branches.csv')))[1:]
 expected=[(s,p,q) for s in range(9,13) for p,q in itertools.combinations(P[:s],2)]
 assert [tuple(map(int,r[:3])) for r in rows]==expected
 by=collections.defaultdict(dict)
 for r in certificates:
  key=tuple(map(int,r[:3]));ij=tuple(map(int,r[3:5]))
  assert key in expected and ij not in by[key]
  by[key][ij]=r
 counts=collections.defaultdict(collections.Counter)
 for r in rows:
  s,p,q,A,B,C,d,w,h=map(int,r[:9]);aux=list(map(int,r[9].split()))
  R=[x for x in P[:s] if x not in (p,q)]
  validate(p,q,R,A,B,C)
  assert d==math.gcd(A,B,C)
  n=math.gcd(p**A-1,p**B*q**C-1)
  while math.gcd(n,math.prod(P[:s]))>1:n//=math.gcd(n,math.prod(P[:s]))
  if w:assert w>P[s-1] and prime(w) and n%w==0
  else:assert n==1
  assert 1<=h<=4 and all(prime(z) and z>P[s-1] for z in aux)
  assert set(by[s,p,q])==set(itertools.product(range(2*h),repeat=2))
  for row in by[s,p,q].values():
   check_branch(row,p,q,s,R,A,B,C,h,aux)
   counts[s]['k'+row[7]]+=1
  counts[s]['total']+=1;counts[s]['direct']+=bool(w);counts[s]['base']+=h==1
 for s,v in counts.items():print(s,dict(v))
 print('All',len(rows),'lattices and',len(certificates),'branches verified.')
if __name__=='__main__':main()
