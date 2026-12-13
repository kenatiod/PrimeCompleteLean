# CRT threshold tree checker

A descending prime list is recommended for performance, not required
for soundness. Each step supplies p,u,v, with u=1 mod M, u=0 mod p,
v=0 mod M, v=1 mod p and gcd(M,p)=1. Check these conditions once per
level. The new representative is (a*u+t*v) mod (M*p) for t=0 or p-1.
Only stop when M>T. At that point a candidate in [1,T] must equal a.
Check all supplied primes at the leaf. The support list is verified
to be a subset of the order's prime support. The checker fails closed
if the steps run out before M>T.

This initial implementation uses arbitrary precision Nat, no native
decide, no external generator as a trusted premise. It exposes
NodeExcluded and check_sound for subsequent chunk assembly.
Pilot: order 3, T=4 (exclusion), T=5 (positive control), and empty
steps (fail-closed control). No production workload or timing claim
is made yet. The next milestone is partition coverage, followed by
the order 20 production test.
