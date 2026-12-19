# Lehmer normalization and narrow-complement capacity census

## Classical result and formal scope

D. H. Lehmer, *On a problem of Størmer*, Illinois J. Math. **8** (1964),
57–79, [DOI 10.1215/ijm/1256067456](https://doi.org/10.1215/ijm/1256067456),
Theorem 1: for a finite allowed prime set containing 2, smooth positive
consecutive pairs arise from positive powers of the fundamental solutions
of x² − 2Δ y² = 1, with Δ smooth, squarefree and Δ ≠ 2, and with smooth
y-coordinate. Lehmer bounds the index by max(3, floor((P+1)/2)), where P
is the largest allowed prime. This is a classical mathematical result,
not a discovery of this project. Our odd-x primitive-divisor proof yields
floor((P+1)/2) also when P < 5 in this normalization.

The existing [specialized Carmichael milestone](TRACK2_PELL_INDEX_BOUNDS.md)
discharges the primitive-divisor hypothesis. The even parameter forces
odd x, irrespective of whether Δ is odd or even. Thus we no longer need
to double the index in order to obtain an upper bound in this parameter
convention.

In [LehmerNormalization.lean](../PrimeComplete/Track2/LehmerNormalization.lean),
Nat.factoredNumbers S is Mathlib's definition of positive S-smooth numbers.
The theorem `lehmer_smooth_neighbors_iff` is the two-way correspondence
with a Mathlib `Pell.IsFundamental` solution, a squarefree Δ ≠ 2, and an
index from 1 through floor((P+1)/2). It assumes 2 ∈ S and q ≤ P for q ∈ S.
The file does not claim an upper bound on the size of the fundamental unit.

Forward: factor m(m+1)/2 as Δ b² and take x = 2m+1, y = 2b.
The smoothness of the two factors supplies smoothness of Δ and y.
The resulting nontrivial Pell solution ensures its parameter is nonsquare,
and Mathlib produces the fundamental unit and a positive index.
The previously verified primitive-divisor and rank theorems bound n.
Reverse: the Pell equation gives 4m(m+1)=2Δ y², so both m and m+1 divide
a smooth positive number. No external conjecture is used.

The related Størmer finiteness formalization used in this repository is
credited to Alexander Benjamin Worth Burns and Ravi Bajaj in
[External/Stormer.lean](../PrimeComplete/External/Stormer.lean).
No assertion of priority for a Lean formalization of Lehmer's theorem
is made without a more exhaustive literature and repository survey.

## Branch-specific index filters

For a normalized parameter D=2Δ, let Q be the odd allowed primes not
dividing D and let c_D(q)=(q-(D/q))/2. For a smooth Pell power with n>1,
the existing unconditional primitive-divisor theorem implies
n divides c_D(q) for at least one q ∈ Q. Moreover τ(n)-1 ≤ |Q|, and
each nontrivial divisor d of n must be assigned a distinct q ∈ Q with
d dividing c_D(q). This supplies filters which depend on D and the finite
allowed prime set alone, without evaluating the fundamental unit.
They are necessary conditions, not a converse. The new normalized interface `normalized_smooth_index_filters` is
machine-checked: it gives membership in the explicit finite union
`normalizedCapacityIndices`, the divisor-count bound, and the full
injective matching, under smoothness alone.

The original squarefree parameter and Lehmer's even parameter must
not be confused when describing parity of the index: an index-two
pair in the former may be an index-one pair in the latter. For example
m=3, m+1=4 corresponds to index 2 for D=3, but index 1 for D=12.
The smooth-triple equivalence itself is independent of the parameter:
t²−1 and t² are smooth iff t−1, t, t+1 are smooth, for t>1. Both this
arithmetic equivalence (`smooth_square_successor_iff_triple`) and the
exact squarefree-parameter Pell index equivalence
(`squarefree_pell_even_index_iff_square_successor`) are machine-checked.
The latter uses the squarefree part uniqueness argument in the converse,
not an assumption that the half-index Pell solution exists.

## Reproducible empirical census

[lehmer_narrow_capacity_census.py](../scripts/lehmer_narrow_capacity_census.py)
enumerates both normalized parameters D=2Δ, with Δ equal to the product
of all odd allowed primes except Q, or twice that product, omitting Δ=2.
For each parameter, it counts the higher indices within the classical
cutoff, then applies the local union of divisors, the divisor count,
and an exact finite matching test. The character-matrix coverage
constraint is intentionally not used.

```sh
python3 scripts/lehmer_narrow_capacity_census.py --orders 13 20 30 40 66 100 --max-complement 3
```

| Order | Branches (complement size ≤ 3) | Raw higher branch-index candidates | After rank union | After divisor count | After matching |
|---:|---:|---:|---:|---:|---:|
| 13 | 598 | 11,960 | 3,068 | 2,644 | 2,020 |
| 20 | 2,320 | 81,200 | 15,474 | 13,086 | 9,173 |
| 30 | 8,180 | 458,080 | 67,891 | 54,182 | 36,310 |
| 40 | 19,840 | 1,706,240 | 181,755 | 144,531 | 93,672 |
| 66 | 91,652 | 14,481,016 | 1,047,556 | 774,544 | 479,224 |
| 100 | 323,600 | 87,372,000 | 4,394,990 | 3,065,269 | 1,823,071 |

The counts agree between two independent exact-integer implementations
(JavaScript and Python). They are **not** counts of smooth pairs, and
are not themselves Lean-certified finite enumeration results. Index 1
is excluded from all displayed counts, not mathematically eliminated.
Coverage remains a separate additional condition for prime-completeness.
The table supports the usefulness of the local filters without asserting
asymptotic behavior of actual smooth pairs or originality of the individual classical ingredients.

An elementary uniform consequence of the local divisor union (not a
separate Lean cardinality theorem yet): for k=|Q|, M=floor((P+1)/2),
the number H_D of higher indices in the union is bounded by
Σ_{q∈Q}(τ(c_D(q))−1) ≤ 2k√M, by pairing small and large divisors.
For fixed k, the fraction of raw higher index slots M−1 surviving even
this first filter therefore tends to zero as P tends to infinity.
This is not an absolute bound on k or an exclusion of the fundamental
solution. It is also not a no-dip or finiteness theorem.

## Verification

The normalized Lehmer equivalence passed at proof source
[5fc4379](https://github.com/kenatiod/PrimeCompleteLean/commit/5fc4379ff6d04ebd9d83feb0ca96622f20353ea0),
[focused run 50420836211](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50420836211).
108 declarations were audited; the six new declarations use only the
standard Lean axioms, with no sorryAx. This is independent of the
production A141399 certificate-tree verification and makes no claim of
termination at 633555.

The additional finite-filter and triple theorems passed in
[8539a8a](https://github.com/kenatiod/PrimeCompleteLean/commit/8539a8a47a1b09217f53ca72ceb60a03c1fd0f3d),
[focused run 50421477661](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50421477661).
All 112 audited declarations use only subsets of the standard Lean axioms;
no sorryAx. In particular the four additional declarations for the finite
capacity filters, direct smooth-triple equivalence, doubling identity,
and original squarefree-parameter parity equivalence passed. No production
certificate-tree replay is claimed.

To reproduce, check out the verified source commit 8539a8a above, run
`lake exe cache get`, and execute the focused compile commands in
[the workflow](../.github/workflows/track2-character-matrix.yml). The
subsequent script and documentation changes do not alter the verified
Lean source.

PR #56 and its reviewed head are unaffected by this isolated development.
