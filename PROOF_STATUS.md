# Proof status

Updated December 3, 2026.

| Claim | Current status |
| --- | --- |
| Finite consecutive smooth-pair set for any finite prime support | Proved in attributed source from external Størmer PR #42040; vendored with attribution; project CI passed (December 3, 2026) |
| Finiteness of prime-complete pairs at fixed order | Lean-checked subset corollary in `PrimeComplete/StormerBridge.lean`; project CI passed |
| Prime-complete code count ≤ 2^r − 1 | Open formalization task; expected from PR's code injection |
| OEIS A118478 and A002072 existence/specification lemmas | Definitions drafted; API and indexing verification pending |
| A118478(r) > A002072(r) for r > 13 | **Open mathematical conjecture** |
| No prime-complete consecutive pairs of order > 8 | **Open mathematical conjecture** |
| Terminal bound: no prime-complete pair starts above 633555 | **Open mathematical conjecture**; expressed explicitly as `Brocard.TerminalPairBound` |
| If the terminal bound holds, Brocard solutions have pair start at most 633555 | **Lean-checked conditional theorem** `Brocard.brocard_pair_bounded` |
| If the terminal bound holds, Brocard factorial indices are at most 15 | **Lean-checked conditional theorem** `Brocard.brocard_factorial_index_le_fifteen` |
| Exact Brocard check for indices 0 to 15 | **Lean-checked finite arithmetic** `Brocard.brocard_finite_audit` |
| Erdős Problem #398, conditional on the terminal pair bound | **Lean-checked conditional theorem** `Brocard.erdos_398_of_terminal`; CI passed December 3, 2026 |
| Every positive consecutive product equal to a primorial is prime-complete | **Lean-checked** `PrimorialPairs.pair_complete_of_primorial`, via Mathlib's primorial-divisor characterization |
| Terminal bound implies primorial upper bound `n < 37` | **Lean-checked conditional theorem** `PrimorialPairs.primorial_index_below_37` |
| Finite set of primorial values with natural upper bound below 37 | **Lean-checked exact enumeration** `PrimorialPairs.finite_primorial_value_audit` |
| No primorial consecutive-pair start larger than 714, conditional on terminal bound | **Lean-checked conditional theorem** `PrimorialPairs.pair_start_le_714` |
| `714 × 715 = 510510 = P₇` is the greatest consecutive primorial product, conditional on terminal bound | **Lean-checked conditional theorem** `PrimorialPairs.greatest_consecutive_primorial_of_terminal`; CI passed December 3, 2026 |
| Formal equivalence of `Brocard.PairPrimeComplete` with the existing indexed `primeComplete` predicate | **Future interoperability lemma**; both are intended to capture prime-complete products but the equivalence has not yet been mechanized |

**No claim of a completed proof of the wall or of termination is made.**
The Brocard result is a genuine proved **implication**: the terminal bound remains
an explicit hypothesis and is not supplied by an axiom or proved here.

The Brocard source uses a prime-divisor characterization of prime-completeness:
`PairPrimeComplete k` means that for some integer bound `b ≥ 2`, a prime
divides `k(k+1)` if and only if it does not exceed `b`. Its exact bridge
to the earlier `primeComplete r k` definition remains a distinct Lean task.

[Successful Brocard CI build (December 3, 2026)](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47120633355).

A passing build only verifies declarations without `sorry`/external axioms
under the pinned dependency. Reviewers should check all dependencies and
run `#print axioms` on theorems of interest.

## External foundation

[Burns and Bajaj, Mathlib PR #42040](https://github.com/leanprover-community/mathlib4/pull/42040),
closed unmerged. We vendor its Størmer file from commit
`4fa662b836fcb34933306d69b4842b6a7673542f`, pin Mathlib to the reachable
master merge-base `6c5a9081e9b704f0d366214e1fd5e68e1538a4b2`,
and use Lean `v4.33.0-rc1`.

The file `PrimeComplete/External/Stormer.lean` is reproduced from the upstream
PR with original copyright and author notices intact. Definitions, wrappers,
and targets elsewhere in this repository are our project code.

## Conditional last consecutive primorial product

The [Lean source](https://github.com/kenatiod/PrimeCompleteLean/blob/dc71057d57db2e9dea0f4d3ebdd63d2e93a1c099/PrimeComplete/PrimorialPairs.lean)
uses exactly the **unproved** `Brocard.TerminalPairBound` hypothesis.
It proves `IsGreatest {m : ℕ | 0 < m ∧ ∃ n, m * (m + 1) = primorial n} 714`.
Mathlib's global `primorial n` is the product of all primes at most `n`,
whose range equals the standard values `P_r` (with repetitions for
composite bounds).

The proof first derives `m ≤ 633555`, then uses
`37# = 7420738134810 > 633555 × 633556 = 401392571580`
to conclude that the primorial's natural upper bound is less than 37.
The Lean finite audit evaluates all 37 possible bounds and the resulting
12 distinct primorial values. The 4 values greater than 510510 are
each strictly between two consecutive products, so cannot equal
`m(m+1)`; for all remaining values `m ≤ 714` follows by monotonicity.
Finally `714×715=17#=510510` supplies the witness.

[Verified GitHub Actions run, December 3, 2026](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47160080595).
The proof is developed in [draft PR #3](https://github.com/kenatiod/PrimeCompleteLean/pull/3).
This is **not** an unconditional classification of all primorial pairs or
a proof that 633555 terminates A141399. No `sorry` occurs in the module.

