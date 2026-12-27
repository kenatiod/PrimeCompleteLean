# Track 2 — Pell index bounds and finite matching

Companion to Section 7 of revision 4 of the combined character matrix
addendum (18 December 2026). This development is isolated from the
production catalogue theorems. The 18 December 2026 milestone closes the
primitive-divisor existence input for positive Pell units with odd first
coordinate; see the specialized Carmichael–Lehmer result below.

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

| Addendum | Lean declaration (PellIndexBounds.lean except where noted) | Inputs beyond the stated Pell/support hypotheses |
|---|---|---|
| Corollary 13 | `two_power_index_bound` | None |
| Theorem 15, count squeeze | `no_prime_complete_of_forced_two_power` | Required prime q₀: its presence forces 2^s to divide the index |
| Theorem 15, abstract capacity squeeze | `no_prime_complete_of_no_doubling_matching` | Required prime q₀: its presence forces 2^s to divide the index, plus local doubling capacity implication |
| Two-adic local order argument | `forced_two_power_of_pell_split` and `doubling_capacity_of_dvd_doubleX` (CombinedCharacterMatrix.lean) | Actual reduced Pell-unit statements; no cyclic-group hypothesis |
| Theorem 15, assembled count squeeze | `no_prime_complete_branch_of_filtered_kernel` (BranchExclusion.lean) | Trivial filtered kernel and Q.card < s |
| Theorem 15, assembled capacity squeeze | `no_prime_complete_branch_of_no_capacity_matching` (BranchExclusion.lean) | Trivial filtered kernel and nonexistence of an injective capacity assignment |
| Compact capacity certificate | `no_prime_complete_branch_of_capacity_shortage_mod_four` (BranchExclusion.lean) | Trivial filtered kernel, D not 3 mod 4, and a Hall shortage |
| Theorem 12 | `divisor_count_of_primitive` | Unramified primitive witnesses at each nontrivial divisor |
| Proposition 14 | `divisor_capacity_matching` | Same primitive witnesses and rank-divides-capacity implication |
| Finite matching exclusion (abstract) | `no_smooth_of_no_divisor_matching` | Same inputs, plus absence of an injective assignment |
| Proposition 14, actual rank | `pell_y_dvd_iff_rank_dvd`, `pell_rank_dvd_half_order`, `primitive_rank_dvd_half_order` (PrimitiveDivisors.lean) | None beyond odd prime, unramified for the half-period bound |
| Proposition 14, actual capacities | `divisor_capacity_matching_of_primitive`, `no_smooth_of_no_divisor_matching_of_primitive` (PrimitiveDivisors.lean) | Unramified primitive existence only (and no assignment for exclusion) |
| Lemma 11, ramification repair | `normalized_ramified_prime_not_square_dvd`, `unramified_of_ordinary_normalized_primitive` (PrimitiveDivisors.lean) | Ordinary primitive witness for the latter; no extra ramification hypothesis |
| Lemma 11, special indices | `unramified_primitive_two`, `unramified_primitive_three`, `unramified_primitive_six`, `unramified_primitive_at_prime_index` (PrimitiveDivisors.lean) | None beyond stated conditions on the Pell solution |
| Lemma 11 and Proposition 14, conditional transfer (historical interface) | `unramified_primitive_of_ordinary_carmichael`, `divisor_capacity_matching_of_ordinary_carmichael` (PrimitiveDivisors.lean) | Ordinary Carmichael existence input; no longer required by the specialized result below |
| All indices > 1 | `unramified_primitive_every_index` (CarmichaelPell.lean) | Positive Pell unit with odd first coordinate; no primitive-existence input |
| Full divisor matching | `unconditional_divisor_capacity_matching`, `unconditional_divisor_count_bound` (CarmichaelPell.lean) | Positive odd-x Pell unit, smoothness (not coverage); positive index for the count bound |
| Lehmer-type upper index bound | `lehmer_index_bound` (CarmichaelPell.lean) | Same positive odd-x Pell unit, n > 1, smoothness, and q ≤ P for q in Q |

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
axiom. The implication is now proved for actual Pell solutions and supplied
to the assembled branch theorem below. The general divisor matching uses
d | M_q instead. Its local rank input is now proved for actual Pell
solutions; the unramified primitive-witness input is discharged by the
specialized Carmichael–Lehmer theorem below.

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
and η^q = η⁻¹ in the nonsplit case. The formal capacity realization is
now complete; see the assembled matching section below.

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

## Assembled doubling-capacity exclusion (verified)

The finite-field bridge is complete. All the following declarations are
in `CombinedCharacterMatrix.lean`:

* `reducePell_pow_normOneOrder`: for odd prime q outside D, the reduced
  unit η satisfies η^N = 1, N = q − (D/q). Frobenius is the identity
  on η in the split case and takes η to its conjugate in the nonsplit
  case. Since η times its conjugate is 1, this works in either quadratic
  algebra and needs no cyclicity theorem.
* `reducePell_pow_two_of_dvd_x`: if q divides the x-coordinate at index
  n, then η^(2n) = −1. This follows directly from the Pell norm equation
  after setting the reduced x-coordinate to zero.
* `two_power_dvd_period_of_half_order`: if a doubled half-period is one
  but the half-period is not one, every period retains the indicated
  two-power. This is a general monoid-element order argument.
* `two_power_dvd_normOneOrder_of_dvd_doubleX`: apply the preceding steps
  at exponent 2^j (relative to any base Pell solution a). The occurrence
  of q in the j-th doubling factor forces 2^(j+2) | N_q.
* `doubling_capacity_of_dvd_doubleX`: consequently j+1 ≤ c_D(q), where
  the actual Lean definition is
  `doublingCapacity D q := (normOneOrder D q).factorization 2 - 1`.
  For odd primes outside D, this is v₂(N_q/2), since N_q is positive
  and even.

In particular, the original local implication is not an assumed input
to the new assembled theorem. In `BranchExclusion.lean`,
`no_prime_complete_branch_of_no_capacity_matching` uses the already
verified filtered character obstruction to select a required prime q₀
and force 2^s | n. It passes the actual finite-field capacity lemma to
`IndexBounds.no_prime_complete_of_no_doubling_matching`. Thus no
positive index can simultaneously cover Q and satisfy odd external
smoothness if the filtered kernel is trivial and the capacity matching
does not exist.

### Compact Hall-shortage certificates

The demands are layers j = 0,...,s−1; a prime q can serve a layer only if
c_D(q) ≥ j+1. For any nonnegative k, the s−k layers j ≥ k can only use
primes from the set

    {q ∈ Q : c_D(q) ≥ k+1}.

When the cardinality of this set is strictly less than s−k, no injective
assignment is possible. The theorem
`IndexBounds.no_doubling_matching_of_capacity_shortage` proves this
using the injection restricted to those late layers. This is a
sufficient certificate of failure, not an assumed Hall theorem or a
formalization of the converse.

`no_prime_complete_branch_of_capacity_shortage_mod_four` assembles this
finite shortage test, the filtered-kernel criterion, and the verified
parity wrapper. Its inputs are the prime data, kernel condition, parity
condition on D, and one shortage inequality. Neither the fundamental
unit nor a Pell index needs to be computed.

### Certified strict improvement example

At order four take D = 10 = 2·5, Q = {3,7}, s = 2. The capacity data are

| q | (D/q) | N_q | c_D(q) |
|---|---:|---:|---:|
| 3 | +1 | 2 | 0 |
| 7 | −1 | 8 | 2 |

The external row at 7 is (0,1), the internal row at 5 is (1,1), and the
internal row at 2 is zero. The filtered matrix has trivial kernel.
Coverage therefore forces 4 | n. The count bound by itself does not
contradict s = 2 = |Q|. But both layers require a positive-capacity prime,
and only 7 is eligible. The Hall shortage at k = 0 is 1 < 2.

All these data and the all-index exclusion are certified in Lean:
`branch10_capacity_three`, `branch10_capacity_seven`,
`branch10_trivial_kernel`, `branch10_capacity_shortage`, and
`no_prime_complete_branch_10_by_capacity`. The cardinality equality is
`branch10_card`. The example is already in the range of the historical
Pell certificates; its value is that the stronger criterion excludes
this mask using just the prime data and a two-column matrix, without
computing the fundamental solution. The proof is not a new order-four
catalogue result.

Claude's count-budget observation explains why the stronger test is
useful: if Q.card < s and some q ≤ p_r has 2^(s+1) | N_q, then
2^(|Q|+2) ≤ p_r+1. Thus the count squeeze can only reach very small
complements in a large order. The capacity version can fail even with
|Q| ≥ s, as demonstrated above. It still needs a trivial filtered
kernel, and the even-fundamental-x case and the narrow index-one
purity obstruction remain open.

## General rank and primitive-divisor repair (18 December 2026)

New module: `PrimeComplete/Track2/PrimitiveDivisors.lean`.

For an odd prime q, let e be the reduced Pell unit in the quadratic algebra
over ZMod q, and let rho = orderOf(e²). The existing reduction lemma gives
q | y_n => e^(2n) = 1. Conversely, if z=e^n has z²=1, then
z*conjugate(z)=1 implies z=conjugate(z), so its imaginary coordinate
vanishes in odd characteristic. Hence

    q | y_n iff rho | n.

For q outside D, N_q=q-(D/q) is even and e^N_q=1 by the already
formalized norm-one period theorem. Therefore rho | N_q/2, without a
fundamental-split hypothesis or any cyclicity theorem. A primitive witness
at a positive index d has rho=d. The definition of
`IndexBounds.UnramifiedPrimitive` now explicitly requires 0<d:
otherwise y_0=0 would make index zero a spurious primitive witness.
The earlier divisor-count applications always used positive divisors.

For the classical existence input, set X=x₁ and define U_n as the y
coordinate of (X,1)^n in Pell parameter X²-1. This entirely
division-free representation gives y_n=y₁ U_n and the recurrence

    U_0=0, U_1=1, U_(n+2)=2X U_(n+1)-U_n.

For X>1 and X odd, an odd primitive divisor of U_d outside X²-1 is an
actual unramified primitive divisor of y_d, since X²-1=D y₁².

* Ramified first occurrence: if q | X²-1, then U_n vanishes modulo q
  iff q | n. The first positive occurrence is q itself.
* Ramified valuation: for q>=5 and q | X²-1, q² does not divide U_q.
  In ZMod(q²), put delta=X²-1; delta²=0. The proof of the
  division-free truncated binomial expansion multiplies both coordinates
  by 6X³, eliminating factorials and negative exponents. For U_q this
  gives q times a factor nonzero modulo q, and 6X³ is invertible
  modulo q². This establishes exactly the one ramified factor needed.
* Growth: U_q>q for q>1 and X>1. Hence at a ramified prime index
  q>=5, a prime divisor of U_q/q is different from q. It cannot be
  ramified, since any ramified divisor at prime index q must equal q.
  The rank theorem then proves it is primitive.
* Exceptional indices: U_2=2X, U_3=(2X-1)(2X+1),
  U_6=2X(4X²-1)(4X²-3). Use an odd prime of X at 2, a prime
  other than 3 of one of the two coprime factors at 3, and a prime
  other than 3 of 4X²-3 at 6. All three witnesses are proved
  unramified and primitive.
* Extra theorem: every prime index d has an unramified primitive
  divisor without Carmichael. If d is ramified use the preceding repair;
  otherwise any prime divisor of U_d must be unramified, and its
  rank is d (it cannot have rank 1). Index 2 is handled separately.

The ordinary Carmichael theorem (see R. D. Carmichael, Annals of
Mathematics 15 (1913–1914), [DOI](https://doi.org/10.2307/1967798);
M. Yabuta, [A Simple Proof of Carmichael's Theorem on Primitive
Divisors](https://www.fq.math.ca/Scanned/39-5/yabuta.pdf), Fibonacci
Quarterly 39 (2001)) concerns an ordinary primitive divisor of a real
Lucas sequence. Its exceptional Fibonacci parameters at index 12 do
not apply to L=2X, M=1 with X>1 odd. The ordinary theorem itself is
not proved in its generality here. The definition `OrdinaryCarmichaelForPell f` is a historical conditional interface: a
proposition supplied as an explicit hypothesis, not an axiom.
It asks for ordinary primitive existence at all d>3 except
6 (including prime indices, which the separate prime-index theorem
now proves independently).

`unramified_primitive_of_ordinary_carmichael` proves the stronger
unramified conclusion for every d>1 from exactly that existence input.
`divisor_capacity_matching_of_ordinary_carmichael` combines it with the
full rank theorem and the already verified finite injection. In
particular, for any smooth index n, each divisor d>1 of n must be matched
injectively with a q in Q satisfying d | (q-(D/q))/2.

## Specialized Carmichael–Lehmer milestone (18 December 2026)

New module: [CarmichaelPell.lean](../PrimeComplete/Track2/CarmichaelPell.lean).

For a Mathlib Pell solution f with f.x > 1, f.y > 0 and f.x odd,
every index n > 1 admits an odd prime q outside D dividing the
y-coordinate of f^n and no earlier positive-index y-coordinate.
This is the specialized unconditional theorem
`unramified_primitive_every_index`. The general classical Carmichael
theorem for arbitrary Lucas sequences is not being claimed.

The proof:

1. Prime-power existence follows by applying the prime-index theorem
   to a power of the base. The valuation-lifting formula for the
   normalized Pell-Lucas U sequence and the rank transfer under
   taking powers reduce all remaining indices to squarefree seeds.
2. For a squarefree composite index n write the formal Möbius quotient
   C_n = N_n / D_n, with numerator and denominator the products of
   U_d for which μ(n/d) is respectively +1 and -1. If n has no
   unramified primitive divisor, every prime's valuation difference
   is at most its valuation in n. This includes ramified primes, whose
   first occurrence is at their prime index. Thus N_n divides n D_n,
   and C_n ≤ n; no assertion of integrality of C_n is needed.
3. For α = X + sqrt(X²-1), with X = f.x > 1 odd, Binet's formula and
   the two Möbius sums give
   C_n = Φ_n(α²)/α^φ(n).
   The Mathlib cyclotomic evaluation bound gives
   C_n > (α - 1/α)^φ(n) > 4^φ(n),
   since α > 5. For squarefree n, n ≤ 2φ(n)² < 4^φ(n).
   This contradicts the upper bound. The verified prime-index result
   supplies the prime seeds; the lifting argument gives all n > 1.

The consequences, under `OddExternalSmooth D (f^n).y Q`, are:

* `unconditional_divisor_capacity_matching`: an injection from the
  nontrivial divisors d of n into Q, with d dividing
  (q - (D/q))/2 at the assigned q.
* `unconditional_divisor_count_bound`: τ(n) - 1 ≤ Q.card for n > 0.
* `lehmer_index_bound`: n ≤ floor((P+1)/2) for n > 1, if every
  q in Q is at most P.

These are **smoothness-only** bounds: Q need not be covered by the
candidate. They apply whether or not the positive odd-x base is
fundamental. The lower-index character-matrix obstruction still needs
coverage; the primitive-divisor proof changes none of those hypotheses.

For the Theory of Dips, an odd fundamental first coordinate x₁ gives
m_n = (T_n(x₁)-1)/2. At the primorial P_r = p_r#, the exact no-dip
condition is T_n(x₁)² < 4P_r+1. The Lehmer bound limits the possible
extension indices n > 1; it does not bound x₁ or assert this inequality.
Every even-index pair also has its immediate doubling preimage:
if n=2k, m_n=x_k²-1 and m_n+1=x_k², requiring the triple
x_k-1, x_k, x_k+1 to be smooth. The even-fundamental-x branches and
fundamental-unit smoothness at index 1 remain separate problems.
The known record at r=27 (p_r=103) is an index-two extension of
m₁=69491291499, producing m₂=19316158377073923834000.
Its logarithmic primorial gap is approximately -9.652; the known
record remains on the dip side of the threshold through r=29. These high-order records are lower bounds on the true
maxima, not certified global maxima.

### Independent review and scope

Claude reviewed the source diff from `659c766` through `86e7bcc`
and confirmed the valuation bound, Möbius/cyclotomic squeeze, the
all-index theorem and the two smoothness-only inequalities by
mathematical and source inspection. Claude also independently checked
the r=27 example. This was not a separate Lean build or an independent
inspection of the run. Ken Clements directs the research; GPT-6
developed the formal proof with Claude's independent constructive review.

The exact verified proof source is
[`86e7bcc`](https://github.com/kenatiod/PrimeCompleteLean/commit/86e7bccb0e5d853c3bd0d520ee0696727c5ba3dc).
This proves neither A141399 finiteness nor termination at 633555, nor
a permanent no-dip theorem. In particular, no index-one bound follows
from existence of primitive primes at indices greater than one.

### Remaining work

* Apply the now-unconditional divisor matching to branch-specific
  exclusion certificates, maintaining the distinction between required
  coverage and smoothness.
* Investigate extension-conditioned parent ceilings, the even-x
  fundamental-unit branches, and index-one fundamental-unit smoothness.
* If desired, prove the reverse Hall-shortage implication for the
  doubling case. The layer eligibility sets are nested, so greedy
  matching from the highest layer succeeds exactly when all suffix
  cardinality inequalities hold. Only the shortage-to-exclusion
  direction is machine-checked at present.
* Certify the computed rank/matching exclusions if integrating the filter
  into LC_Solver.

The new module contains no user-defined axioms. No proof of eventual closure
is claimed: index one has no nontrivial divisors and requires no doubling
layers. For Q empty the specialized primitive-divisor theorem excludes all indices
n > 1 for the positive odd-x family, but cannot resolve smoothness of the
fundamental solution.

## Reproduce the focused check

Install Git and the Lean version manager elan, which provides \`lake\`.
From a terminal, clone the repository and check out the verified proof
source (or the corresponding merged source):

```sh
git clone https://github.com/kenatiod/PrimeCompleteLean.git
cd PrimeCompleteLean
git checkout 86e7bccb0e5d853c3bd0d520ee0696727c5ba3dc
lake exe cache get
```

Run the focused check from the project root:

```sh
mkdir -p .lake/build/lib/lean/PrimeComplete/Track2
lake env lean -o .lake/build/lib/lean/PrimeComplete/Track2/CombinedCharacterMatrix.olean PrimeComplete/Track2/CombinedCharacterMatrix.lean
lake env lean -o .lake/build/lib/lean/PrimeComplete/Track2/PellIndexBounds.olean PrimeComplete/Track2/PellIndexBounds.lean
lake env lean PrimeComplete/Track2/BranchExclusion.lean
lake env lean -o .lake/build/lib/lean/PrimeComplete/Track2/PrimitiveDivisors.olean PrimeComplete/Track2/PrimitiveDivisors.lean
lake env lean PrimeComplete/Track2/CarmichaelPell.lean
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


[Focused run 50380133532](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50380133532) passed at source commit `5448152710ed2b2368000e503a02284f05b74424`. All 39 audited declarations report exactly `propext`, `Classical.choice`, and `Quot.sound`; none report `sorryAx`. The five new finite-field and local capacity results, the Hall-shortage theorem, both assembled matching results and the five audited concrete D = 10 results all passed. The preceding run 50379615475 verified the local capacity results but failed on an ambiguous subtype projection in the Hall-shortage injection; the corrected proof makes that projection explicit and changes no theorem statements. The whole-branch doubling-capacity exclusion is now fully realized from actual Pell solutions. The full divisor-to-prime matching still needs the rank-of-apparition implication and unramified primitive existence.


[Focused run 50385092608](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50385092608) passed at source commit `38786985dba50f5fbb769dcd8c290bd1025ada81`. All 62 audited declarations (23 new), including the actual rank constraint, actual-rank matching, normalized Lucas transfer, ramified congruence and valuation, exceptional indices, all prime indices and the conditional ordinary-to-unramified Carmichael transfer, report only subsets of `propext`, `Classical.choice`, `Quot.sound`; none report `sorryAx` or a native allowance. Intermediate runs 50383529542 and 50384511682 failed on coordinate reduction and dependent recurrence rewrites; the final corrections do not weaken any mathematical hypotheses or conclusions. Ordinary Carmichael existence remains an explicit proposition input, not a machine-proved theorem; no production-catalogue replay or A141399 tail closure is claimed.


[Focused run 50416920649](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50416920649) passed at source commit `86e7bccb0e5d853c3bd0d520ee0696727c5ba3dc`. All 102 audited declarations report only subsets of `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx`. In particular the squarefree seeds, all-index existence, unconditional matching and counting, and Lehmer-type bound are checked. This is the specialized Carmichael–Lehmer milestone, not production certificate-tree replay or A141399 tail closure.
