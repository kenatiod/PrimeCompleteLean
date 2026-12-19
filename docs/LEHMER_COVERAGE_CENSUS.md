# Coverage-aware narrow-complement Pell census

This is a reproducible computational experiment for **prime-complete**
consecutive pairs, not a census of actual smooth pairs and not a Lean-certified
finite certificate. It extends the smoothness-only census in
[LEHMER_NORMALIZATION.md](LEHMER_NORMALIZATION.md). The classical index
theorems are attributed there to Lehmer and Carmichael. The combination of
full support, filtered character kernels and finite divisor matching is the
branch-exclusion mechanism investigated here.

## Parameter and parity conventions

Let the allowed primes be the first r primes, P = p_r, and let Q be a subset
of the odd primes with size k at most 3. Put R equal to the product of the odd
allowed primes outside Q. Consider the two original squarefree parameters
d = 2R and d = R (omit d = 1). In Lehmer's convention they correspond to
D = d and D = 4d respectively (D = 2Δ). At any q in Q, the Legendre symbols
of d and D agree, so c_q = (q - (d/q))/2 agrees in both conventions.

The matrix is built on the primes dividing the **squarefree** d, not on D
when D = 4d. If d is not 3 modulo 4, the original fundamental x is odd
(the existing Lean theorem `odd_x_of_mod_four_ne_three`). For odd
d = 1 modulo 4, every Pell solution has odd x and even y. The maps
(x,y) ↦ (x,y/2) and (x,y) ↦ (x,2y) identify the Pell solution
groups in parameters d and 4d, preserve x and multiplication, and
therefore preserve their fundamental units and indices. For even d
there is no normalization change.

For d = 3 modulo 4, the original fundamental x could be even.
The normalized fundamental may then be the square of the original one.
**No coverage-forcing test is applied to any such branch**; retain its
normalized smoothness-only candidates, including index 1. This is a
conservative policy, not an assertion that those fundamentals are even.

Full prime coverage forces every q in Q to divide y in either parameter
because q is odd and coprime to the squarefree part. Smoothness restricts
the odd external prime divisors of y to Q. The census ignores the
additional coverage condition at 2 when 2 is not in d: necessary tests
can safely omit that condition.

## Combined necessary tests

1. At an index n > 1, a primitive divisor lies in Q, so n divides at
   least one c_q. The finite list consists of 1 and the union of these
   divisor lists.
2. The number τ(n) - 1 of nontrivial divisors of n is at most k.
3. Every distinct nontrivial divisor a must be assigned a distinct q in Q
   with a | c_q. The script checks the exact finite injection by backtracking.
   Passing matching is only a necessary condition on an actual pair.
4. If the original fundamental x is known odd, filter the character
   matrix by the external primes with 2^s | c_q, for s ≥ 1. The internal
   rows are unchanged. If the filtered matrix has trivial kernel, full
   Q coverage forces 2^s | n. The script uses the largest such s, or 0
   when this test does not force a positive power of 2. Note that
   c_q even is equivalent to (-d/q) = +1, precisely the condition for
   the external character row to be active.

If s > 0 then **index 1 itself is excluded** in that branch. If no higher
index survives all tests either, the entire branch is excluded at every
positive index without computing its fundamental unit. If s = 0,
index 1 is retained regardless of the higher-index list.

The Lean bridge in `LehmerNormalization.lean` is
`coverage_filtered_index_necessary` and
`no_prime_complete_branch_of_empty_covered_indices`. Its hypotheses
require actual certificates of the trivial kernel and an empty candidate
list; the Python census does not supply kernel-checkable certificates
for all enumerated branches. The mathematical implication is distinct
from the external computation of the matrix ranks and matching.

Focused Lean proof run [50422972341](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50422972341)
passed at proof commit `c996a4f13cc235d5e537638c54c0df3526694700`.
The log contains 114 axiom reports; both new declarations depend only
on `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.

## Results

Summed over k = 0, 1, 2, 3 (disjoint complement sizes at each order).
"Forced" means index 1 rejected by a nonzero forced exponent s.
"Whole" means index 1 and every higher index rejected.
"Old count" is the subset rejected by s > k alone.

| Order | Branches | Smoothness-only higher indices | Coverage-aware higher indices | Forced | Whole | Old count | Additional whole via matching |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 13 | 598 | 2,020 | 1,525 | 200 | 55 | 22 | 33 |
| 20 | 2,320 | 9,173 | 6,974 | 702 | 154 | 49 | 105 |
| 30 | 8,180 | 36,310 | 27,294 | 2,510 | 630 | 206 | 424 |
| 40 | 19,840 | 93,672 | 70,364 | 6,085 | 1,438 | 491 | 947 |
| 66 | 91,652 | 479,224 | 353,693 | 28,616 | 7,681 | 3,275 | 4,406 |
| 100 | 323,600 | 1,823,071 | 1,334,499 | 101,107 | 29,078 | 12,008 | 17,070 |

In these runs the forced rank-plus-divisor-count test rejects exactly the
same whole branches as the old count test. All additional whole-branch
rejections shown above come from the stronger injection test.

At order 100 there are 87,372,000 raw higher-index hypotheses. The final
higher-index count is about 1.53% of that number. It is still increasing
in absolute terms: the thinning is **relative**, not a decreasing absolute
search space or proof of asymptotic termination. At order 100, 80,808 branches
have unresolved original fundamental parity and are deliberately not
subjected to the coverage filter. Three branches at each tested order
retain index 1 alone. Do not interpret the number of surviving hypotheses
as a count of actual solutions or assert an asymptotic rate for the
survivor counts from the upper bound alone.

## A representative additional whole-branch exclusion (order 13)

Take d = 15,192,762,585, the product of
3, 5, 7, 11, 13, 23, 29, 37, 41. The odd complement is Q = {17, 19, 31}.
The original parameter is 1 modulo 4; its fundamental x is odd without
evaluating it. The local capacities, in Q order, are (8, 10, 15).

With columns in the listed prime order, least-significant bit first,
the nine internal row masks are
(362, 183, 279, 348, 414, 174, 393, 114, 349).
They have rank 8. At s = 3 only q = 17 contributes an external row,
mask 495; the combined rank is 9. Thus full coverage requires 8 | n.
The primitive-divisor rank list contains only one positive multiple
of 8, namely 8. The crude count permits it (τ(8)-1 = 3 = |Q|).
But its distinct nontrivial divisors 2, 4, 8 need distinct primes:
only q = 17 has a capacity divisible by 4 or by 8. No injection exists.
Hence every positive index, **including 1**, is ruled out by these tests.

This is a reproducible arithmetic example, not a new concrete Lean
certificate. Existing formally checked concrete certificates for d = 570570
and d = 10 remain in BranchExclusion.lean.

## Reproduction and scope

From the repository root:
```sh
python3 scripts/lehmer_coverage_census.py --orders 13 20 30 40 66 100
```

See [lehmer_coverage_census.csv](lehmer_coverage_census.csv) for all
per-complement counts. The script also tests all 28 known A141399 starts,
compares the smoothness-only totals to the old census at small orders,
cross-checks optimized row ranks against the original character matrix
implementation at orders 2, 3, 5 and 13, and checks the example above.
For the 28 known-start regression alone, fundamental units are computed
to recover the actual indices. None is computed in the census itself.

The census does not establish any statement about all orders or about
unrestricted complement size, and does not establish the no-dip conjecture:
full coverage is essential to the extra filter. Its value is the all-index
exclusion of specific entire Pell branches in the prime-complete problem.
