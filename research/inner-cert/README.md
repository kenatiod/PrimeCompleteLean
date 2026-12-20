# Inner census certificate pilot

On the research branch, stage the pinned sources as in
[inner-cert.yml](../../.github/workflows/inner-cert.yml). Run the benchmark from the
generated standalone project after building PrimeComplete.Track2.InnerCert.
It needs Lean, Python 3, GNU time, g++, OpenMP and GMP. The 256 witnesses
are regenerated from cubic-cost, with both input hashes checked.

## What the checker proves

A row gives an odd positive Pell witness, a proposed cap on its smooth part,
a list of prime factors of that cap with multiplicity, a square-root hint
and a list of possible positive base ordinates. The cap can be too large.
The quotient must be coprime to 191 factorial. The list may also overestimate.

For a divisor z of the cap, try t = floor(hint times z divided by cap).
The generator takes hint = floor(sqrt(d) times cap). The checker only uses
the strict inequalities t² < dz²+1 < (t+1)². If either fails it requires
z in the retained list. Its correctness is independent of rounding.
In the divisor traversal, skipping a prime p is sound when p does not
divide the remaining target. The next branch can skip repeated copies
of p without losing that target. Unsorted factors may duplicate work.

The theorem sound recovers an odd positive base and an exponent in 1 through
96 for every smooth inner pair supplied as a positive Pell solution.
The base ordinate must be retained. Its viable indices include the actual
exponent. The missing primes are exactly the complement of the pair support.
The exponent is relative to the odd base, which can be the square of the
ordinary fundamental unit.

## Exceptional indices

RankSet.smooth_inclusion invokes unramified_primitive_every_index from
[the specialized proof](../../PrimeComplete/Track2/CarmichaelPell.lean)
at each divisor greater than one. Its hypotheses are x > 1, y > 0 and
odd x. No general Lucas theorem with an unresolved list of exceptions is
used. Index one is inserted explicitly.

## Limits

The pilot benchmarks the witness and divisor checks. It does not certify
the complete parameter list, the numerical rank computation, all powers,
or the final outer exclusion. The finite theorem remains computer-assisted.
