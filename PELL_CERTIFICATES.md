# Small-order Pell certificates

The goal is `SmallOrderCertificate`, bounding all prime-complete pair
starts of orders 1–13 by 633555. There are 16,369 full-support reduced
exponent codes across these orders. For each code the parameter is
d = product of p for odd coordinates and p^2 for even coordinates.

## Trust model

The external solver gives ANY positive integer solution X^2 - d Y^2 = 1,
and a decomposition Y = B*C with gcd(d,C)=1. It is not trusted to
find a fundamental solution or factor the entire Y.

By the verified Størmer theorem a positive smooth solution (x,y) must
be fundamental. Every positive witness is a power of it; hence y divides
Y. Since each prime of y divides d and C is coprime to d, y divides B.
The checker therefore verifies either 1+d B^2 <= (2*bound+1)^2 or,
for every divisor t of B, that 1+d t^2 is nonsquare or its square root is
at most 2*bound+1. The candidate x=2m+1 must then satisfy the bound.
It independently verifies coverage of all parameters for every order,
so absence of a row cannot silently certify exclusion.

The general soundness theorem is standard-only. Finite certificate
execution initially uses the explicitly approved native_decide trust
model. A later kernel-checked or compact modular certificate may reduce
that trust and the size of supplied integers.

## Pilot and scaling

The submitted pilot contains 120 rows, orders 1 through 6. The solver
is reproducible via scripts/generate_pell_rows.py; Lean does not assume
the solver correct. Orders 7–13 remain to be supplied and verified.
Direct continued fractions for large non-square d and large witnesses
may be impractical. Efficient squarefree-parameter solvers, compact
units, and verified residue-based divisor caps are possible extensions.
The pilot uses actual integer witnesses and an explicit divisor check;
no assertion is made that the same representation will scale to 13.
