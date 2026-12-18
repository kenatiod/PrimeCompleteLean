# Track 2 — Pell index bounds and finite matching

Companion to Section 7 of revision 4 of the combined character matrix
addendum (18 December 2026). This development is isolated from the
production catalogue theorems.

## Formal interface

`OddExternalSmooth D Y Q` says every odd prime dividing the integer
`Y` but not `D` belongs to the finite set `Q`. If `D` is a squarefree
divisor of a primorial and `Q` consists of its odd complement primes,
smoothness of the corresponding pair supplies this condition. The theorem
`oddExternalSmooth_of_prime_support` constructs precisely this filtered
set from a finite prime support of `Y`. Full support is NOT assumed by the
upper bounds. The lower bound, by contrast, comes from the presence of a
specified odd complement prime q₀. The corrected branch exclusions combine
`(q₀ : ℤ) ∣ (f^n).y` with `OddExternalSmooth`. A prime-complete candidate
must satisfy both when q₀ lies in the odd complement of D. Smooth pairs
that omit q₀ are not excluded by these theorems.

The elementary part uses actual Mathlib Pell solutions and their powers.
If the positive solution has odd first coordinate, every positive power
has odd first coordinate. If 2^s divides n, write n = 2^s k and start with
a = f^k. The doubling recurrence produces s factors of y_n. Every factor
is odd, exceeds one, and is coprime to D; any prime dividing a factor
cannot divide a later one (the next x is -1 modulo that prime, and all
later x are 1). Choosing one prime per factor thus defines an injection
from Fin s into Q, not just an informal counting argument.

## Status by result

| Addendum | Lean declaration in PellIndexBounds.lean | Inputs beyond the stated Pell/support hypotheses |
|---|---|---|
| Corollary 13 | `two_power_index_bound` | None |
| Theorem 15, count squeeze | `no_prime_complete_of_forced_two_power` | Required prime q₀: its presence forces 2^s to divide the index |
| Theorem 15, capacity squeeze | `no_prime_complete_of_no_doubling_matching` | Required prime q₀: its presence forces 2^s to divide the index, plus local doubling capacity implication |
| Two-adic local order argument | `forced_two_power_of_nonsquare` | Abstract group generator power, nonsquare and group-order hypotheses; not yet the finite-field realization |
| Theorem 12 | `divisor_count_of_primitive` | Unramified primitive witnesses at each nontrivial divisor |
| Proposition 14 | `divisor_capacity_matching` | Same primitive witnesses and rank-divides-capacity implication |
| Finite matching exclusion | `no_smooth_of_no_divisor_matching` | Same inputs, plus absence of an injective assignment |

The primitive witnesses must be odd, outside D, divide the actual Pell y
at the given index and divide no earlier positive Pell y. An unramified
primitive divisor of the normalized Lucas sequence y_d/y_1 at d > 1
provides exactly such a witness. Different indices cannot choose the same
prime. The divisibility `y_d | y_n` for `d | n` is proved using the
Pell multiplication law.

The abstract capacity function in the doubling theorem counts permissible
doubling layers. To instantiate it, let
N_q = q - (D/q), and M_q = N_q/2. A prime q dividing x_(2^j k) has
the corresponding norm-one element raised to index 2^j k of order four.
Thus 2^(j+2) divides N_q, so j+1 <= v_2(M_q). The matching interface is
parameterized by that implication, rather than postulating it as a Lean
axiom. The general divisor matching uses d | M_q instead.

## Review correction

Claude identified a mismatch between the former branch hypotheses and the
character argument: smoothness alone does not require the presence of the
particular obstructing prime. For example, D = 255255 at order 9 has odd
complement {19, 23}; x₁ = 1267111, y₁ = 2508 gives m = 633555, a smooth
candidate that omits 23. The corrected theorems explicitly assume q₀ divides
the candidate y-coordinate before applying the lower-index constraint.
The proof scripts use that hypothesis, not the smoothness hypothesis, to
obtain 2^s dividing n. This is a correction to the intended interface,
not a claim that the former conditional Lean implications were logically
invalid.

The same branch gives an example with a genuinely failing character row:
raise the order to 15 (p_r = 47). For q₀ = 47, D ≡ 45, b₁ = 1309 ≡ 40
modulo 47, so (-D/47) = +1 and (b₁/47) = -1. The norm-one group order is
48; Proposition 8 forces 8 dividing n whenever this q₀ is present.
Direct modular recurrence from (x₁,y₁) ≡ (38,17) gives the first eight
y-coordinates modulo 47 as 17, 23, 39, 27, 39, 23, 17, 0. The smooth
index-one candidate still exists and omits 47. This illustrates why the
required-prime hypothesis cannot be replaced by smoothness even when the
actual character obstruction applies.

## Lower-index bridge: witness extraction

The new declarations in `CombinedCharacterMatrix.lean` separate the
character argument from coverage and smoothness:

* `internalEntry_sum_eq_zero`: the internal rows vanish on any genuine
  squarefree split, without requiring any complement primes.
* `exists_obstructing_prime_of_trivial_kernel`: a genuine split with
  b ≠ 1 and trivial combined-matrix kernel supplies an odd prime q₀ in
  Q, outside D, with (-D/q₀) = +1, (b/q₀) = (-a/q₀) = -1.
* `exists_obstructing_prime_of_fundamental_split`: for positive u,v with
  a u² + 1 = b v² and fundamental y₁ = 2uv, the existing square-successor
  lemma rules out b = 1 at index one. Applying the preceding theorem to
  the filtered complement supplies the same witness with
  2^(s+1) | q₀ - (D/q₀). Here s = t+1 in H^(t).
  Existence of the positive split for odd x₁ is still supplied as an
  explicit input to this declaration.

Neither witness theorem assumes the fundamental solution is smooth or
has full support. Coverage of the witness prime will be used only in
the candidate to which the lower-index bound is applied.

### Denominator-free finite-field proof

Claude's review confirms the preceding half-order calculation and simplifies
it. Let q be an odd prime outside D = ab with (b/q) = -1, and let
R = F_q[T]/(T²-D). Set χ = (D/q), N = q-χ. The extra sign (-D/q) = +1
is needed by the external row but not by the half-order identity itself.
The integer numerator w = bv+uT satisfies

    w² = b η,     w * conjugate(w) = b,
    η = (bv²+au²) + 2uvT.

Frobenius and Euler's criterion give T^q = χT. In the split case w^q=w,
so w^(q-1)=1 by cancellation of the invertible scalar b. In the nonsplit
case w^q=conjugate(w), so w^(q+1)=b. In each case, using
b^((q-1)/2) = -1 in F_q,

    η^(N/2) = -1.

Both cases are implemented uniformly by Mathlib's two-coordinate
`QuadraticAlgebra (ZMod q) (D : ZMod q) 0`. There is no irreducibility
assumption and no cyclicity theorem. The local characteristic and the
Frobenius formula are proved explicitly. If q divides y_n, then the
reduced Pell power is scalar of norm one, so η^(2n)=1. The element order
divides N but not N/2; the quotient of N by that order must be odd.
Thus 2^(s+1) | N implies 2^s | n. This uses order of a single monoid
element, not cyclicity or the cardinality of a norm-one group.

* `modQuad_frobenius`: coordinate form of Frobenius.
* `reducedSplitUnit_half_order`: the denominator-free identity, requiring
  only nonzero character of D and the nonsquare character of b.
* `reducePell_pow_two_of_dvd_y`: reduction is multiplicative; coverage of
  q forces the square of that Pell power to be one.
* `two_power_dvd_of_half_order`: the elementary period-divisibility step.
* `forced_two_power_of_pell_split`: the lower-index result on actual
  Pell powers. The x-coordinate equality is derived from the split,
  y-coordinate equality and positivity.
* `exists_forced_prime_of_fundamental_split`: combines the filtered
  matrix with the local lower-index theorem, providing exactly the
  required-prime input for the two existing branch exclusion theorems.

The preceding on-paper computation was checked over 182,224 admissible
residue-class tuples through q=47 by GPT-6. Claude independently reports
755,900 checks of actual positive splits with m < 20,000 and q < 400,
including 369,282 with (-D/q) = -1. These checks are not used in the proof.

For capacity, the same Frobenius calculation for any norm-one unit gives
η^N = 1 without the nonsquare assumption: η^q = η in the split case
and η^q = η⁻¹ in the nonsplit case. The formal capacity realization
remains a separate task.

## Positive split and whole-branch count assembly

The input split is no longer an assumption:

* `even_y_of_odd_x_of_not_four_dvd`: odd x gives even y for any Pell
  parameter not divisible by 4, by expanding the equation with odd
  coordinates and deriving 4 | D if y were odd.
* `positive_pell_squarefree_split`: for positive squarefree D, put
  m = (x-1)/2, t = y/2. The equation gives m(m+1) = D t².
  Mathlib's positive squarefree decomposition gives m = a u²,
  m+1 = b v². Coprimality makes ab squarefree; comparing the parity of
  prime valuations in the two square-times-squarefree decompositions
  gives ab = D, and cancellation plus positivity gives uv = t.
* `exists_positive_pell_split`: for a product of distinct primes,
  construct the Boolean vector z by membership of each prime in b.
  This recovers the exact split products, with no input factorization
  of the fundamental solution and no smoothness assumption.
* `exists_forced_prime_of_odd_fundamental`: combine the preceding
  theorem with the previously verified witness and index bridge.
  Only an odd first coordinate of the fundamental solution is supplied.

The separate `BranchExclusion.lean` imports the matrix and index-bound
components. Its theorem `no_prime_complete_branch_of_filtered_kernel`
states that, for a fundamental solution with odd x, trivial kernel of
the matrix filtered by 2^(s+1) | N_q and Q.card < s, there is no positive
index with both full Q-coverage and odd external smoothness. In particular
take Q to be the odd complement. The condition does **not** claim that
the filtered matrix is injective in general, nor does it exclude smooth
pairs that lack required primes. It makes no use of Carmichael.

### Example (now a Lean instance certificate)

At r=8 take D=P₈/17=570570, whose prime columns are
(2,3,5,7,11,13,19), and Q={17}. The nonzero rows of the matrix filtered
at s=3 are, in external-then-internal order,

    0 1 1 1 1 0 0
    1 0 1 0 1 0 0
    1 1 0 1 0 1 0
    0 1 1 1 0 1 1
    1 0 0 1 1 1 1
    1 0 1 1 1 1 1
    1 1 0 0 0 1 0

The omitted internal row at 2 is zero. The integer determinant of this
square submatrix is +1 (computed by exact Bareiss elimination), so the
kernel over F₂ is trivial. Here (D/17)=1, N₁₇=16, (-D/17)=1; the
filtered row requires 2^3 | n if 17 occurs. D is even, so every
Pell x-coordinate is odd. The count bound allows at most one doubling
layer since Q.card=1. The branch is therefore excluded. The example
uses no computation of its fundamental solution. Initially the determinant
was an independent integer calculation. The verified Lean instance now
certifies the actual filtered character matrix and its trivial kernel,
without relying on an unverified determinant calculation.

### Parity scope (independent review)

Odd fundamental x remains an explicit hypothesis of the original assembled theorem.
For any integer D not congruent to 3 modulo 4, it is automatic: even x in
x² − Dy² = 1 would give Dy² ≡ 3 (mod 4), forcing odd y and D ≡ 3 (mod 4).
For D ≡ 3 (mod 4) with even fundamental x, only even indices yield pairs;
at index 2k, m = D y_k² and m+1 = x_k², so b = 1 and the current
character extraction does not apply. D = 15, with fundamental (4,1), gives
the genuine order-three prime-complete pair (15,16). This case requires
its own treatment. The new Lean parity criterion `odd_x_of_mod_four_ne_three`
and wrapper `no_prime_complete_branch_of_filtered_kernel_mod_four` discharge
the parity input whenever D is not congruent to 3 modulo 4.

See [the milestone record](TRACK2_COUNT_EXCLUSION_MILESTONE.md) for the
review, exact verification anchor, and remaining limitations.

### Verified concrete exclusion

`BranchExclusion.lean` now includes `branch570570_primeProd`,
`branch570570_trivial_kernel`, and `no_prime_complete_branch_570570`.
Lean verifies the prime columns, the complement membership under the
2-adic filter, all raw Jacobi bits using `norm_num`, the internal diagonals
and external row, and then the kernel using seven explicit integer row
combinations (the inverse of the nonzero-row submatrix). Finally the parity
wrapper and the singleton complement instantiate the all-index exclusion.
This is a kernel-checked finite certificate with no native-evaluation
allowance. The result needs neither a computed fundamental solution nor
any upper bound on the index or size of a potential pair.

This is a template for certifying a mask in LC_Solver, not a claim that
all masks at large order pass the test. The earlier named milestone is
preserved as a historical snapshot; the two proposed follow-up items
(parity and the specific instance) are complete.

## Remaining work
* Prove the local order/capacity implication and assemble the capacity
  squeeze.
* Formalize Lemma 11 (Carmichael and the exceptional/ramified cases) to
  discharge the primitive-witness input to Theorem 12 and Proposition 14.
* Certify the computed rank/matching exclusions if integrating the filter
  into LC_Solver.

The new module contains no user-defined axioms. No proof of eventual closure
is claimed: index one has no nontrivial divisors and requires no doubling
layers. For Q empty the elementary bound excludes even positive indices
but cannot resolve smoothness of the fundamental solution.

## Reproduce the focused check

From the project checkout on the review branch:

```sh
mkdir -p .lake/build/lib/lean/PrimeComplete/Track2
lake env lean -o .lake/build/lib/lean/PrimeComplete/Track2/CombinedCharacterMatrix.olean PrimeComplete/Track2/CombinedCharacterMatrix.lean
lake env lean -o .lake/build/lib/lean/PrimeComplete/Track2/PellIndexBounds.olean PrimeComplete/Track2/PellIndexBounds.lean
lake env lean PrimeComplete/Track2/BranchExclusion.lean
```

The source prints the transitive axiom dependencies of the main theorems.
This focused build does not build the large production certificate tree.

## Verification record

Focused [GitHub Actions run 50350525134](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50350525134) passed on 18 December 2026 at source commit `916e4d41f3e928f6bb3cd5a7fe90d1dd7c9824f6`. The existing character-matrix theorem and all eight audited index-bound theorems report exactly `propext`, `Classical.choice`, `Quot.sound`; none report `sorryAx`. This was the pre-correction source. The subsequent correction replaces the two branch-wide theorems to distinguish required-prime coverage from smoothness. The elementary upper bound, group argument and general divisor matching are unchanged.

Corrected [focused run 50352574519](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50352574519) passed at source commit `7e009fba2a5be28881ca2088d81d04e38485cff1`. The corrected count and capacity exclusions and the six other audited index-bound declarations report exactly `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`. This is the focused check, not an entire production certificate-tree replay.


[Focused run 50366100879](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50366100879) passed at source commit `73ba11f548132b905e7c3efbda5a201b8bd8f222`. Both new witness-extraction declarations, the original combined matrix theorem, and all eight audited index-bound declarations report exactly `propext`, `Classical.choice`, `Quot.sound`, with no `sorryAx`. The preceding run at `8b5cfe2b08dc0c9e2a6e04b8c3d3bd529e6deed0` failed because the two nonzero cases of `jacobiSym.trichotomy` were handled in reverse order; the corrected proof changes no theorem statement. At that commit the half-order proof and capacity realization were still on-paper targets; see the later verification below.


[Focused run 50369238275](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50369238275) passed at source commit `25b21ce51cbb61a5e0a0bf9497e397076e6ca78f`. The five newly audited declarations (`modQuad_frobenius`, `reducedSplitUnit_half_order`, `reducePell_pow_two_of_dvd_y`, `forced_two_power_of_pell_split`, `exists_forced_prime_of_fundamental_split`), the three previously audited matrix declarations, and all eight audited index-bound declarations report exactly `propext`, `Classical.choice`, `Quot.sound`, with no `sorryAx`. The two intermediate runs failed on ambiguous multiplication rewrites in the dependent quadratic-algebra type and a missing explicit ring argument to `CharP.neg_one_ne_one`; no theorem statement or mathematical hypothesis was changed in the repairs. The final source establishes the required-prime lower-index bridge conditional only on the explicitly supplied positive fundamental split and matrix hypotheses. At that commit the split was not yet derived from odd x₁, and the count exclusion was not yet assembled in a single declaration (see the subsequent run). Capacity and primitive-divisor inputs remain separate tasks.


[Focused run 50372089903](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50372089903) passed at source commit `fb455b5dc2bc141587bc3372637e02d5a59b53ae`. All 21 audited declarations, including the four new parity/split/odd-fundamental statements and `no_prime_complete_branch_of_filtered_kernel`, report exactly `propext`, `Classical.choice`, `Quot.sound`; none report `sorryAx`. Two intermediate checks failed due to successor notation, prime-divisor API/cast mismatches, then equality orientations. The repairs change no mathematical hypotheses. The workflow now emits the two component oleans and checks the assembly, without building production certificates. The entire local count-exclusion theorem is formalized; it still requires a trivial filtered-matrix kernel, an odd fundamental first coordinate, and the stated complement cardinality inequality.


[Focused run 50377253373](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50377253373) passed at source commit `58dc757876fb479993a09c6e4ceaa99f76311207`. All 26 audited declarations report exactly `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`. The five additional declarations are `odd_x_of_mod_four_ne_three`, `no_prime_complete_branch_of_filtered_kernel_mod_four`, `branch570570_primeProd`, `branch570570_trivial_kernel`, and `no_prime_complete_branch_570570`. The intermediate runs 50375386060, 50375999488, and 50376590674 failed on integer parity witness representation and normalization of Jacobi symbols inside finite diagonal sums. The final proof separates the raw character table from the finite arithmetic and changes no theorem statements. The verified focus is the parity criterion and concrete all-index branch exclusion, not the capacity realization or Carmichael theorem still listed above.
