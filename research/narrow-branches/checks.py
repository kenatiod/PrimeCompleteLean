"""Exact local checks on the higher-index argument. Optional archive path as argument."""
from math import gcd, isqrt, log
from fractions import Fraction as F
from collections import Counter
import sys,zipfile
assert F("2.646")**2>7
assert F("1.4")*30**10*7**4*F("2.646")<526*10**16
assert 526*10**16*81**7*164<F(".20")*10**35
assert 35*F("2.303")<81
assert F("1.4")*30**3*3*10 < 30**6
assert (14*81**7)**2 < 10**35 and 35*F("2.30") > 80
def cheb(x,n):
    a,b=1,x
    for _ in range(n):a,b=b,2*x*b-a
    return a
def test(x,n,d):
    U=[0,1]
    for _ in range(n):U.append(2*x*U[-1]-U[-2])
    for p in primes:
        if p>n:break
        if n%p or p==2:continue
        h=p//2
        a,b=U[h+1]+U[h],U[h+1]-U[h]
        assert a*b==U[p] and U[n]%U[p]==0 and 0<b<a
        assert (a-b)*x<a and a<(2*x)**p
        assert p%gcd(a*b,d)==0 and gcd(a,b)==1
        count['odd prime divisors tested']+=1
    if n%4==0:
        b=2*x*x-1
        assert U[n]%(4*x*b)==0 and gcd(2*x*b,d) in (1,2)
        count['multiples of 4']+=1
primes=[i for i in range(2,200) if all(i%j for j in range(2,i))]
count=Counter()
for x in range(2,202):
    for n in range(3,101):test(x,n,x*x-1)
print("synthetic controls",dict(count))
if len(sys.argv)>1:
    count.clear()
    with zipfile.ZipFile(sys.argv[1]) as z:
        for line in z.read('pell_hits_1_43_cap44.csv').splitlines()[1:]:
            _,_,s,m,d,n,*_=map(int,line.split(b',')[:6])
            if n<3:continue
            lo,hi=1,2*m+1
            while hi-lo>1:
                mid=(lo+hi)//2
                if cheb(mid,n)<2*m+1:lo=mid
                else:hi=mid
            x=hi
            assert cheb(x,n)==2*m+1 and d*isqrt((x*x-1)//d)**2==x*x-1
            test(x,n,d)
            count['pairs']+=1
    print("archive",dict(count))
