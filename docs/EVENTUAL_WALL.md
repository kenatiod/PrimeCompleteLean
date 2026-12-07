# Eventual Wall under x1z

This development formalizes a conditional strengthening of Track 1,
not the conjecture that the Wall starts at order 14.

Let q_r = p_(r+1) - 1, an integer cutoff containing exactly the first r
primes. Write a_r = A118478(r) and b_r = A002072(r). For all positive r,
the defining properties of the attained extrema give

    theta(q_r) <= log(a_r(a_r+1)) <= 2 log(a_r+1)
    P+(b_r(b_r+1)) <= q_r.

Chebyshev gives theta(q_r) >= (log 2 / 2) q_r eventually. Thus if
a_r <= b_r, then q_r <= (4/log 2) log(b_r+1).
The previously proved LogSeparation hypothesis gives some C > 4/log 2
such that C log(m+1) <= P+(m(m+1)) for all sufficiently large m.

If a_r <= b_r and r is sufficiently large, b_r must be large as well
by the preceding Chebyshev inequality (q_r >= r). Apply LogSeparation
at b_r to obtain C log(b_r+1) <= q_r, a contradiction. This avoids a
prime number theorem or explicit fractional-power asymptotics and
handles small exceptional m uniformly.

The Lean conclusions in PrimeComplete/Track1/EventualWall.lean:

- eventualWall_of_logSeparation
- eventualWall_of_x1z
- eventualWall_of_xyz

Each asserts the existence of some R such that A002072(r) < A118478(r)
for all r > R. The axiom policy permits only standard Lean axioms.
These declarations do not import the production Pell certificate modules.
The cutoff R is not effective from the conjectural finiteness hypothesis.
The exact Wall from order 14 remains an open conjecture.

## Verified status

All seven eventual-Wall declarations compiled and passed the standard-only
transitive axiom audit in [CI #47913783180](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47913783180)
at [f8372b6](https://github.com/kenatiod/PrimeCompleteLean/commit/f8372b606f8cf2361dd442193427c25a744fccb3).
There were 212/212 successful principal audits and 8/8 fixture audits.
No native_decide or sorryAx occurs in the new theorem dependencies.

## From eventual Wall to termination

If the Wall holds at every order greater than R, every prime-complete pair
has order at most R. Its support is contained in the first R primes, so
it belongs to the finite smooth-pair set of order R by Størmer's theorem.
A141399 is nonempty (1 is a term); hence finiteness implies existence of a
greatest term. The explicit wrappers in
[A141399Finiteness.lean](../PrimeComplete/OEIS/A141399Finiteness.lean)
passed [CI #47917639840](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47917639840); they share the OEIS set definition with the exact closure
module and use no finite catalogue or production certificate.

The earlier direct Track 1 conditional finiteness proof is independent of
Størmer; this new route via eventual Wall makes the cross-track relationship
explicit. Neither route determines the last term.

All eight new supporting and termination declarations passed the standard-only
axiom policy, bringing the principal audit to 220/220. The full production
regression also passed [CI #47917519051](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47917519051).
The original exact-closure reproduction launcher remains pinned to its
previously reproduced revision; see the separate [Track 1 CLI instructions](../reproduce/README.md#reproduce-track-1-without-production-certificates).
