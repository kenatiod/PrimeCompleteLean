"""Exact external audit of all 41-smooth consecutive pairs, reusing order-13 witnesses.
Input: pinned LC_Solver Certificates_v7/order_13 directory.
"""
import argparse
import gzip
import json
import math
from pathlib import Path
from sys import set_int_max_str_digits
set_int_max_str_digits(0)
P = (2,3,5,7,11,13,17,19,23,29,31,37,41)
PRIMORIAL=math.prod(P)


def mul(u,v,D,M):
    a,b=u
    c,d=v
    return ((a*c+D*b*d)%M,(a*d+b*c)%M)


def modpower(x,y,k,D,M):
    u=(1,0)
    v=(x%M,y%M)
    while k:
        if k&1:
            u=mul(u,v,D,M)
        k>>=1
        if k:
            v=mul(v,v,D,M)
    return u


def divisors(es):
    ds=[1]
    for p,e in zip(P,es):
        ds=[a*p**j for a in ds for j in range(e+1)]
    return ds


def audit(directory):
    seen=set()
    pairs=set()
    count=0
    max_divs=0
    raw_cap=(0,0)
    for path in sorted(Path(directory).glob("masks_*.jsonl.gz")):
        with gzip.open(path,"rt",encoding="utf-8") as f:
            for line in f:
                row=json.loads(line)
                mask=row["mask"]
                assert row["r"]==13 and 0<mask<8192 and mask not in seen
                seen.add(mask)
                D,Q,d,x,y,k,B,c=map(lambda nm:int(row[nm]),("D","Q","d","x","y","k","B","c"))
                assert D==math.prod(p for i,p in enumerate(P) if mask&(1<<i))
                assert D*Q==PRIMORIAL and d==D*Q*Q
                assert x>1 and y>0 and x*x-D*y*y==1 and k>0 and B>0
                assert 0<c<d and math.gcd(d,c)==1
                es=row["exponents"]
                assert len(es)==13 and all(type(e) is int and e>=0 for e in es)
                assert B==math.prod(p**e for p,e in zip(P,es))
                assert modpower(x,y,k,D,Q*B*d)[1]==Q*B*c
                # The certified Pell witness has y-coordinate Q*B*C, with
                # C coprime to the full primorial. See accompanying proof.
                ds=divisors([e+(not bool(mask&(1<<i))) for i,e in enumerate(es)])
                raw_cap=max(raw_cap,((math.isqrt(1+D*(Q*B)**2)-1)//2,mask))
                count+=len(ds)
                max_divs=max(max_divs,len(ds))
                for z in ds:
                    w=1+D*z*z
                    a=math.isqrt(w)
                    if a*a==w and a>1 and a%2==1:
                        m=(a-1)//2
                        assert 4*m*(m+1)==D*z*z
                        pairs.add(m)
    assert seen==set(range(1,8192))
    print("validated witnesses",len(seen))
    print("divisors checked",count)
    print("maximum per witness",max_divs)
    print("smooth pair starts",len(pairs))
    print("greatest start",max(pairs))
    print("raw upper cap, mask",raw_cap)
    print("top ten",sorted(pairs)[-10:])
    return pairs


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("directory",type=Path)
    args=p.parse_args()
    audit(args.directory)
