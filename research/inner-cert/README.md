# Inner census certificate pilot

On the research branch, stage the pinned sources as in
[inner-cert.yml](../../.github/workflows/inner-cert.yml). Run the benchmark from the
generated standalone project after building PrimeComplete.Track2.InnerBlock.
It needs Lean, Python 3, GNU time, g++, OpenMP and GMP. The 256 witnesses
are regenerated from cubic-cost, with both input hashes checked.

## What the checker proves

A row gives an odd positive Pell witness, a proposed cap on its smooth part,
a list of prime factors of that cap with multiplicity, a square-root hint
and a list of possible positive base ordinates. The cap can be too large.
The quotient must be coprime to 191 factorial. The list may also overestimate.

For a divisor z of the cap, try t = floor(hint times z divided by cap).
The generator takes hint = floor(sqrt(d) times cap). The checker only uses
the strict inequalities t² < dz²+1 < (t+1)². Even values of dz²+1 cannot be odd squares. For odd values failing the strict inequalities it requires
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

## Direct ceiling proof

InnerPowers scans the first 96 powers of each retained base. For a start
m above K, write N=m(m+1) and C=N/gcd(N,(191!)^8). If C>1 and C is
coprime to 191!, then a prime of C contradicts smoothness. Otherwise we
must demonstrate at least six primes above 3 in the product. The exponent
eight is a convenience. Any failure to extract the small factors can only
make the test harder to pass. InnerBlock combines this with the witness
proof and concludes a height bound for every listed d. Its statement uses
a natural multiplier z, which can be taken as the absolute value of a
signed multiplier.

The generated batch theorems use the explicit support through 191 and
K=25,632,980,991. They need no supplied index or minimality hypothesis.
The assertion concerns all smooth starts with at most five distinct prime
factors above 3. It makes no assertion about an omitted row. The small
controls include an intentionally nonminimal witness and a mutation
deleting the smaller root.

## Full data preflight outside Lean

After running the cubic-cost replay, from this directory run

```sh
g++ -O3 direct.cpp -lgmpxx -lgmp -o direct
./direct < ../cubic-cost/newrows
python3 profile.py ../cubic-cost/newrows ../cubic-cost/recovered
```

The direct route tries all 13,572 smooth bases without budget pruning.
Of 1,302,912 powers, 18,052 already meet the height bound, 1,283,909
have a demonstrated external factor and 951 exceed the support budget.
The first count is not a count of smooth starts.

The rank route starts with 8,015 budget-compatible bases. Of 769,440
indices, 247,971 belong to the rank set, 147,561 survive the divisor
test and 43,682 survive the support test. Exact smoothness gives the
same 8,580 triples as the independent full-power reconstruction.

## Limits

The full divisor walk would visit 54,927,251 leaves before support
pruning. The largest row alone has 245,760 leaves. The 256-row pilot
is a benchmark, not full coverage. The remaining work includes checking
the other rows, proving coverage of the parameter family and assembling
the outer exclusion. The separate four-eligible-prime statement needs an
additional check of the norm factors. No independent kernel replay or
Comparator check is claimed here.

## Generate the full Lean input locally

Use Python 3.10 or later, the same pinned Lean project and the hash-checked
newrows from cubic-cost. In this directory run

```sh
g++ -O3 -fopenmp generate.cpp -lgmpxx -lgmp -o generate
OMP_NUM_THREADS=4 ./generate < ../cubic-cost/newrows >full.wit
python3 partition.py ../cubic-cost/newrows full.wit parts
sha256sum full.wit parts/manifest
```

The expected digests are

```
44f16ac1c3aa2894ce166ccdf8cfd16cd16106c29ab5e9eaf304a769a8c86912  full.wit
7167e9b5eed85327d576302c0165863a101281dd44030b964396b95dee44241f  parts/manifest
```

The manifest contains module name, first and last d, row count, leaf count,
input bytes and source SHA-256. It covers 725 independent modules and
707,196,917 bytes of Lean source. The generator recomputes Pell witnesses
from the earlier continued-fraction method. A check of the generated data
alone does not validate Lean proofs. Run each module in the staged Lean
environment. No generated witness file or compiled object is tracked.
