"""Independent continued-fraction cross-check. Optional, outside the Lean trust base."""
import re
from math import isqrt
from pathlib import Path

def solution(d):
    root = isqrt(d)
    if root*root == d:
        raise ValueError('square parameter')
    m, q, a = 0, 1, root
    p0, p, r0, r = 0, 1, 1, 0
    while True:
        p0, p = p, a*p+p0
        r0, r = r, a*r+r0
        m = q*a-m
        q, rem = divmod(d-m*m, q)
        if rem or q <= 0:
            raise ArithmeticError(d)
        if q == 1:
            if p*p-d*r*r == -1:
                p,r = p*p+d*r*r, 2*p*r
            if p*p-d*r*r != 1:
                raise ArithmeticError(d)
            return p,r
        a = (root+m)//q

src = Path(__file__).with_name('Parity11.lean').read_text()
rows = src.split('def remaining :')[1].split(']')[0]
ds = [int(d) for d in re.findall(r'\((\d+),', rows)]
certs = [(int(d),int(x),int(y)) for d,x,y in
         re.findall(r'  certify (\d+)\s+(\d+)\s+(\d+)',src)]
even = []
for d in ds:
    x,y = solution(d)
    if x%2 == 0:
        even.append((d,x,y))
        print(d, 'digits of x and y:', len(str(x)), len(str(y)))
if len(ds)!=273 or len(set(ds))!=273 or len(even)!=11 or even!=certs:
    raise SystemExit('residual data or witnesses disagree')
print('All eleven witnesses reproduced from the 273 parameters.')
