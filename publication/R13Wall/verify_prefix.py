"""Independent bounded prefix check. Python 3.8+, no archive or third-party libraries."""
from math import prod, isqrt

primes = (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113)
P = prod(primes)
B = (isqrt(4*P-3)-1)//2
assert B*(B+1) < P <= (B+1)*(B+2)
roots, modulus = [0], 1
floors = {}
for r,p in enumerate(primes[:22],1):
    inv = pow(modulus,-1,p)
    roots = [v for a in roots for b in (0,-1)
             if (v := a + modulus*((b-a)*inv % p)) <= B]
    modulus *= p
    if r >= 14:
        floors[r] = min((v for v in roots if v),default=B+1)
        # Count whole periods, then the partial period (including residue zero).
        blocks, rem = divmod(B,modulus)
        count = blocks*(1 << r) + sum(a <= rem for a in roots) - 1
        print('CRT',r,len(roots)-1,'positive least residues through min(B,P_r-1),',
              count,'positive integer roots through B')
assert roots == [0]

def kernels(r):
    if not r:
        yield 1
        return
    for d in kernels(r-1):
        yield d
        yield d*primes[r-1]

def collect():
    starts = {}
    limit = 2*B+1
    for D in kernels(21):
        if D == 1:
            continue
        # Convergents to sqrt(D) until the first norm +1 solution or the bound.
        a0 = a = isqrt(D)
        u, v = 0, 1
        old, x, prev, y = 1, a, 0, 1
        while x <= limit:
            if x*x-D*y*y == 1:
                X, Y = x, y
                while X <= limit:
                    if X%2:
                        m = X//2
                        z = m*(m+1)
                        level = 0
                        for i, p in enumerate(primes[:21],1):
                            if z%p == 0:
                                level = i
                                while z%p == 0:
                                    z //= p
                        if z == 1:
                            assert m not in starts
                            starts[m] = level
                    X,Y = X*x+D*Y*y, X*y+Y*x
                break
            u = a*v-u
            v = (D-u*u)//v
            a = (a0+u)//v
            old,x = x,a*x+old
            prev,y = y,a*y+prev
    return starts

if __name__ == '__main__':
    starts = collect()
    for r in range(14,22):
        rows = [m for m,s in starts.items() if s <= r]
        print('level, count, bounded maximum, CRT floor',r,len(rows),max(rows),floors[r])
        assert max(rows) < floors[r]
    for left,right,c in [(14,14,500000000000),(15,16,2000000000000),(17,19,3000000000000000),(20,21,600000000000000000000)]:
        top = max(m for m,s in starts.items() if s <= right)
        assert top < c <= floors[left]
        print('block',left,right,top,'<',c,'<=',floors[left])
