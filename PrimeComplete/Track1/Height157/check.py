"""Validate saved height witnesses with stock Python integers only. No LLL or floating point."""
import json,sys
from math import prod,isqrt
from pathlib import Path
if not __debug__:raise RuntimeError("Do not use -O")
def series(a,b,bits):
 # 2 atanh(a/b), scaled by 2^bits, 0 <= a/b <= 1/3.
 assert 0<=3*a<=b and b>0
 n=bits//3+3
 w=(a<<bits)//b; s=0
 for i in range(n):
  s+=w//(2*i+1)
  w=w*a*a//(b*b)
 return 2*s,2*s+8*n+8
def logs(ps,k):
 bits=k+64
 lo,hi=series(1,3,bits)
 assert lo*1000>693<<bits and hi*1000<694<<bits
 t=[]
 for p in ps:
  j=p.bit_length()-1
  a,b=series(p-2**j,p+2**j,bits)
  x=(j*lo+a)>>64
  assert (j*hi+b)>>64==x
  t.append(x)
 return t
def dot(r,s):return sum(a*b for a,b in zip(r,s))
def certify(q,k,h,U):
 ps=[p for p in range(2,q+1) if all(p%i for i in range(2,isqrt(p)+1))]
 n=len(ps)
 assert ps[-1]==q and len(U)==n and all(len(r)==n and all(type(v)==int for v in r) for r in U)
 t=logs(ps,k)
 B=[r+[dot(t,r)] for r in U]
 # Exact scaled Schur complements on the lower triangle of the Gram matrix.
 A=[[dot(r,s) for s in B[:i+1]] for i,r in enumerate(B)]
 prev=1;small=None;need=2*h*h+(h+1)**2 if q==157 else 4*h*h+(4*h+1)**2
 for i in range(n):
  d=A[i][i]
  assert d>need*prev,(q,k,i,d//prev,need)
  if small is None or d//prev<small:small=d//prev
  for j in range(i+1,n):
   for l in range(i+1,j+1):
    z,r=divmod(A[j][l]*d-A[j][i]*A[l][i],prev)
    assert r==0
    A[j][l]=z
  prev=d
 # det(U)^2*(1+||t||^2) = det(B B^t).
 assert prev==1+dot(t,t)
 print(q,'H',h,'K',k,'min-floor',small,'need',need,'strict slack',small-need,flush=True)
def check(q,chain,proof):
 assert q in (157,199)
 P=prod(p for p in range(2,q+1) if all(p%i for i in range(2,isqrt(p)+1)))
 h=(q+1)//2*(2000+694*(8*P).bit_length())*(isqrt(2*P)+1)//693+2
 for k in chain:
  assert 1<=k<h
  U=proof[f'{q}-{k}']
  certify(q,k,h,U);h=k
 print('PASS',q,'m < 2^'+str(h))
if __name__=='__main__':
 proof=json.loads(Path(__file__).with_name('matrices.json').read_text())
 check(157,[4621,580,530,440,385,380,371],proof)
 check(199,[7307,828,690],proof)
