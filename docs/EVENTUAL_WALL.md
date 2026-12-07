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

The intended Lean conclusions in PrimeComplete/Track1/EventualWall.lean:

- eventualWall_of_logSeparation
- eventualWall_of_x1z
- eventualWall_of_xyz

Each asserts the existence of some R such that A002072(r) < A118478(r)
for all r > R. The axiom policy permits only standard Lean axioms.
These declarations do not import the production Pell certificate modules.
The cutoff R is not effective from the conjectural finiteness hypothesis.
The exact Wall from order 14 remains an open conjecture.

Status: proposed formalization; CI compilation and transitive audit required.
