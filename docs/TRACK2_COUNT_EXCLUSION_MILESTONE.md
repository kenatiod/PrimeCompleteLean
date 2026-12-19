# Track 2 milestone — whole-branch count exclusion

**18 December 2026 · A141399 unconditional research track**

> Historical snapshot at the count-exclusion milestone. The two parity/example follow-ups were completed at verified source [58dc757](https://github.com/kenatiod/PrimeCompleteLean/commit/58dc757876fb479993a09c6e4ceaa99f76311207); the finite-field doubling-capacity implication and assembled matching exclusion subsequently passed at [5448152](https://github.com/kenatiod/PrimeCompleteLean/commit/5448152710ed2b2368000e503a02284f05b74424). See the [current companion record](TRACK2_PELL_INDEX_BOUNDS.md). The named milestone branch itself remains unchanged.

## Achievement

The character-matrix obstruction, its realization in the reduction of a Pell unit modulo a prime, and the elementary doubling-factor bound now form a single machine-checked branch-exclusion theorem:

`PrimeComplete.Track2.no_prime_complete_branch_of_filtered_kernel`
(in [BranchExclusion.lean](../PrimeComplete/Track2/BranchExclusion.lean)).

For a squarefree Pell parameter D given by a product of distinct primes,
let f be its fundamental solution and Q its finite set of odd complement
primes. If f.x is odd, the combined character matrix filtered at
2^(s+1) | q − (D/q) has trivial kernel, and Q.card < s, there is no positive
index n for which every q in Q divides the y-coordinate of f^n and all
odd prime divisors of that coordinate outside D lie in Q. With Q the odd
complement of D in the primorial this excludes a prime-complete pair in
the entire branch, not only within a size cutoff.

The theorem combines four previously separate steps:

1. Derive the positive squarefree split from the Pell equation and odd
   fundamental x; no supplied factorization of the fundamental unit.
2. Use the internal rows and trivial filtered kernel to extract a
   required complement prime q₀ whose character is obstructing.
3. Reduce the Pell unit in the quadratic algebra over F_q₀; the
   half-order identity forces 2^s | n when q₀ divides the candidate y.
4. The doubling factors require distinct odd primes outside D; smoothness
   therefore bounds the number of doubling layers by Q.card, contradicting
   the forced index.

This distinction is essential: the lower bound uses **coverage** of q₀,
and the upper bound uses **smoothness**. The result does not claim that
all smooth candidates cover Q. It does not use Carmichael's theorem.

## Verification record

* Verified Lean source: [fb455b5](https://github.com/kenatiod/PrimeCompleteLean/commit/fb455b5dc2bc141587bc3372637e02d5a59b53ae).
* [Focused Actions run 50372089903](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50372089903): completed successfully.
* All 21 audited declarations report precisely `propext`,
  `Classical.choice`, and `Quot.sound`; no `sorryAx`.
* Companion documentation at [c005e09](https://github.com/kenatiod/PrimeCompleteLean/commit/c005e09bce04a99ab036b6e6ca759a87837f04f2)
  records the earlier verification steps and reproduction commands.
* The milestone records focused verification, not a replay of the complete
  production certificate tree; it is separate from the production
  catalogue closure theorems.

## Independent mathematical and source review

Claude reviewed the five new declarations through fb455b5 and the
documentation through c005e09: the odd-x/even-y argument, positive
squarefree split and split-vector extraction, odd-fundamental witness
extraction, and assembled count exclusion. Claude found the statements
and proofs correct by inspection. This review was not a separate Lean
build or an independent inspection of the Actions run.

Claude also independently reproduced the example D = P₈/17 = 570570,
Q = {17}, s = 3. Here (D/17) = (−D/17) = 1 and N₁₇ = 16. The seven
nonzero rows of the filtered matrix form a 7-by-7 matrix of integer
determinant +1, hence with trivial kernel over F₂. Coverage forces
8 | n, whereas smoothness permits at most one doubling layer. The
rank of apparition of 17 is 8, as independently checked. D is even, so
the fundamental x is odd, without needing to compute that unit. The
matrix arithmetic remains an independently checked integer calculation,
**not yet a separately machine-checked Lean instance**.

## Scope and the parity limitation

The assembled theorem still takes odd fundamental x as a hypothesis.
For squarefree D not congruent to 3 modulo 4, odd x follows directly:
an even x in x² − Dy² = 1 would require Dy² ≡ 3 (mod 4), forcing
odd y and D ≡ 3 (mod 4).

For D ≡ 3 (mod 4) with even fundamental x, an odd-index Pell power has
even x, while a prime-complete pair can arise at index 2k via
m = D y_k², m+1 = x_k² (b = 1). For instance D = 15 has fundamental
(x,y) = (4,1), and its index-two pair is (15,16), of order 3. These
branches are **not** excluded by the current theorem. They need separate
treatment, not an assumption that odd x always holds.

Even in the odd-x case, no theorem says the filtered matrix has trivial
kernel for every large D. In particular D = P_r has no external rows.
The purity of fundamental solutions in this narrow core remains open.
This milestone is an unconditional exclusion criterion under explicit,
branch-specific hypotheses; it is not a proof of A141399 finiteness
or of termination at 633555.

## Next work

1. Formalize the parity criterion D ≢ 3 (mod 4), so odd fundamental x
   is automatic for those parameters.
2. Provide an explicit Lean instance for D = 570570, Q = {17}, s = 3,
   certifying injectivity of the seven-column matrix over F₂ and applying
   the assembled theorem. This will be a template for branch certificates.
3. Realize the finite-field norm-one capacity implication and assemble
   the stronger matching exclusion.
4. Formalize the unramified primitive-divisor lemma (Carmichael and its
   exceptional/ramified cases) for the general divisor-count and matching
   criteria.
5. Investigate the even-fundamental-x branches and the narrow
   fundamental-unit smoothness obstruction separately.

See [the companion document](TRACK2_PELL_INDEX_BOUNDS.md) for the
individual declarations, historical checks, exact matrix and build commands.

## Collaboration

Ken Clements directs the prime-complete research program; GPT-6 developed
and assembled the Lean proofs, with mathematical and source-level review
by Claude. The independent review exposed the coverage-versus-smoothness
interface error during development and clarified the odd-fundamental
parity scope. Both corrections are integral to this milestone record.
