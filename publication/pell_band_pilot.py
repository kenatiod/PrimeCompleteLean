"""Pell band pilot. Use with assertions enabled.
Each row counts D whose largest prime is the indicated prime.
The order 20/21 band is for the four-block refinement only.
D with smaller largest prime must still be handled even at higher orders.
"""
from math import prod,isqrt,gcd

ps=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]
H=2*177792166982737481308293+1
def kernel(r):
 if not r:yield 1;return
 for d in kernel(r-1):yield d;yield d*ps[r-1]
def cert(D,L):
 # convergent just before the denominator exceeds the allowed limit
 a0=isqrt(D);a=a0;u=0;v=1
 old,x,prev,y=1,a,0,1
 while y<L:
  u=a*v-u;v=(D-u*u)//v;a=(a0+u)//v
  old,x=x,a*x+old;prev,y=y,a*y+prev
 n=abs(old*old-D*prev*prev)
 if n==1 or 2*n*H>=prev*D:
  return False
 assert 0<prev<L and gcd(old,prev)==1
 assert old*old!=D*prev*prev+1
 return True
if __name__=='__main__':
 import sys
 rows = [(14,500000000000),(15,2000000000000),(16,2000000000000),(17,3000000000000000),(18,3000000000000000),(19,3000000000000000),(20,600000000000000000000),(21,600000000000000000000)]
 if '--high' in sys.argv:
  rows = [(i,600000000000000000000) for i in range(1,22)]
 total=0
 for i,lo in rows:
  count=sum(cert(d*ps[i-1],lo) for d in kernel(i-1))
  print(i,count,(1<<(i-1))-count,flush=True)
  total += count
 if '--high' in sys.argv:
  print("covered, remaining",total,2**21-1-total)
  assert total == 2075214
