# Character-signature-conditioned Pell matching

This extends the coverage-aware census in
[LEHMER_COVERAGE_CENSUS.md](LEHMER_COVERAGE_CENSUS.md).
The parameter conventions and conservative parity rule are unchanged.
The census considers the original squarefree d = 2R or R with
R the product of odd allowed primes outside Q, |Q| ≤ 3.
For d = 3 modulo 4, original fundamental-unit parity is unresolved
and no character-signature test is applied.

## Mathematical refinement

Write a genuine positive odd fundamental as the split a u² + 1 = b v²,
ab = d, with y₁ = 2uv. The nonzero Boolean split vector w lies in the
kernel of the internal character matrix. For q odd and outside d, let
c_q = (q - (d/q))/2 and let the signature bit be (b/q) = -1.
The half-order identity in the reduced quadratic algebra is

    η^c_q = (b/q).

If c_q is even, rank r_q = ord(η²) divides c_q/2 exactly when the
signature bit is zero. When the bit is one, r_q divides c_q but does not
divide c_q/2. Full coverage additionally forces 2^v₂(c_q) | n for
each negative-sign prime. Odd capacities are left unchanged.

An actual primitive prime assigned to nontrivial divisor a of n must
have rank exactly a. Accordingly for a fixed signature the finite
matching graph requires:

- a | c_q for every edge;
- if c_q is even, a | c_q/2 iff the signature bit is zero;
- full coverage forces the specified 2-parts of n.

Keep an index if at least one possible signature admits an injection
and passes coverage. Smoothness-only and coverage-dependent restrictions
remain distinct. The zero signature can retain index 1 only if a
**nonzero** internal-kernel vector maps to it.

## Exact projected kernel signatures

The Python implementation eliminates internal rows over GF(2).
The external character functionals at even capacities are reduced
modulo the internal row space. Their remaining columns span the
exact image of the internal kernel, using its free coordinates.
Every nonzero vector in that image has a nonzero preimage.
Zero is included only if the dimension of the internal kernel exceeds
the rank of the projection. This gives exactly the signatures obtained
by enumerating every nonzero internal-kernel vector, without exponential
enumeration in the internal nullity. At most 2^|Q| signatures occur.

The regression test directly enumerates **every nonzero internal-kernel
vector** for all applicable narrow branches at orders 2, 3, 5, 8 and
13, comparing the resulting signature sets to this projection. It also
checks actual signatures and matching for the 28 known A141399 starts.
The census does not evaluate fundamental units; only the known-start
regression does.

## Results

Totals over complement sizes 0 through 3. Previous and new higher-index
counts exclude index 1. Previous whole means the earlier coverage-filtered
census; new whole means character-signature matching.

| Order | Branches | Previous higher | New higher | Index 1 excluded | Previous whole | New whole | Extra whole |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 13 | 598 | 1,525 | 1,402 | 200 | 55 | 61 | 6 |
| 20 | 2,320 | 6,974 | 6,413 | 702 | 154 | 192 | 38 |
| 30 | 8,180 | 27,294 | 25,401 | 2,510 | 630 | 787 | 157 |
| 40 | 19,840 | 70,364 | 65,480 | 6,085 | 1,438 | 1,850 | 412 |
| 66 | 91,652 | 353,693 | 331,993 | 28,616 | 7,681 | 9,379 | 1,698 |
| 100 | 323,600 | 1,334,499 | 1,257,893 | 101,107 | 29,078 | 34,666 | 5,588 |

At order 100, 34,666/323,600 (10.71%) of the narrow branches fail
at all positive indices; 5,588 more than before (19.22% increase).
There are 222,493 branches (68.75%) for which index 1 has not been ruled
out. In particular, 80,808 parity-unresolved branches are deliberately
unfiltered by coverage. The new test does not reduce the index-1 core,
and higher-index counts still increase in absolute terms with order.
There is no claimed asymptotic result, no proof of A141399 closure,
and no application of coverage-specific restrictions to general smooth pairs.

All 24 baseline rows (six orders x four complement sizes) reproduced
exactly when compared on the common fields.

### A new whole-branch exclusion

At order 13 take d = 8,254,436,190, Q = {29,31,41},
with capacities (14,15,20). The original x₁ is odd because d is even.
The internal kernel has dimension one; its unique nonzero vector
has the projected signature (+,·,-) in Q order; q=31 is unused because its capacity 15 is odd. The actual three Jacobi signs, as independently checked from the fundamental unit, are (+,-,-). Full coverage therefore requires
4 | n. The previous combined test still admitted n = 4, assigning
divisors 2 and 4 to primes 29 and 41.

With the signature, q=29's rank divides 7, q=31's rank divides 15,
and q=41's rank divides 20 but not 10. **No prime in Q can be primitive
at index 2**. Every allowed n is divisible by 4 and hence by 2, so
every positive index is excluded by the specialized Carmichael theorem.
No fundamental unit is needed. Five other order-13 branches are
additionally excluded. The arithmetic witness list is
[lehmer_signature_order13_witnesses.csv](lehmer_signature_order13_witnesses.csv).

## Lean verification

The following are machine-checked:

- `reducedSplitUnit_half_order_residue`
- `pell_split_half_order_eq_one_iff`
- `fundamental_split_signature_data`
- `signature_conditioned_index_necessary`
- `no_prime_complete_branch_of_signature_obstruction`

Focused proof commit `3127ec967c0c289f27280c8c6c6a3dd90826a4da`,
[run 50425157545](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50425157545),
passed with 119 axiom reports and no sorryAx. The five declarations use
only ordinary Mathlib/Lean axioms (propext, Classical.choice, Quot.sound).
The proof checks the mathematical implication; the complete census still
uses external finite computations. Individual exclusion certificates
are a separate verification task.

All 61 order-13 concrete certificates have been drafted on the separate
[track2/order13-certificates](https://github.com/kenatiod/PrimeCompleteLean/tree/track2/order13-certificates)
branch (commit `cdd31a3390b4e70f746da9d8ccff93d4adc5a315`). The initial run
[50425893941](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50425893941)
of the 55 prior exclusions failed on Lean decidability of the concrete
matrix product and reduction of the factorization-based Hall predicates.
This is not a verified certificate module. It remains isolated from the
verified theoretical development until these reduction/proof obligations
are resolved. No claim of machine-checking all 61 numerical exclusions
is made yet.

## Reproduce

From repository root:

```sh
python3 scripts/lehmer_signature_census.py --orders 13 20 30 40 66 100 \
  --witnesses-order13 order13.csv
```

See [lehmer_signature_census.csv](lehmer_signature_census.csv).
