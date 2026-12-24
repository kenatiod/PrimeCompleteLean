# Proof status

Updated December 24, 2026.

**A141399 is completely classified through order 13.** The [Lean proof](PrimeComplete/OEIS/A141399Kernel.lean)
shows that the positive starts $m$ for which $m(m+1)$ is prime-complete
and has at most 13 distinct prime factors are exactly the 28 known starts.
Every one of those products has order at most 8. Any additional start must
therefore have order at least 14 and greatest prime factor at least 43.

**The open problem** is to exclude every such additional start. Even
unconditional finiteness of A141399 remains open. The two conditional
proofs below each give the full catalogue and greatest start 633555.

## A141399 at year-end

| Claim | Status and Lean evidence |
| --- | --- |
| Exact catalogue through order 13 | **Proved** by `A141399_order_le_13_eq_catalogue` using Pell certificates and a finite sieve |
| No pairs of orders 9–13 | **Proved** by `no_primeComplete_order_nine_through_thirteen` |
| Any new start has order at least 14 | **Proved** by `A141399_new_start_order_ge_fourteen` |
| No pairs of order 14 or greater | **Open** |
| Full catalogue assuming the Wall, A118478(r) > A002072(r) for every r > 13 | **Conditional** on the Wall by [`A141399_kernel_closure_of_wall`](PrimeComplete/OEIS/A141399Kernel.lean) |
| Full catalogue assuming the effective X1Z bound below | **Conditional** on this bound alone by [`A141399_kernel_closure_of_R13`](PrimeComplete/OEIS/R13Closure.lean) |

### Effective X1Z bound (December 17)

For every positive start $m$ with $P$ the greatest prime factor of
$m(m+1)$ and $P>41$, assume

$$
\log m \le \frac{67}{20}P^{2/3}-\frac{27}{2}.
$$

The [R13 assembly](docs/R13_CLOSURE.md) derives the exact catalogue,
cardinality and greatest term from this one hypothesis. All three proofs
passed independent kernel replay with only the three standard Lean axioms.
The bound itself remains conjectural. See the [reproduction instructions](reproduce/r13/README.md).

### Track 2 and the Palomar companion project

The [December 18 Pell results](docs/TRACK2_PELL_INDEX_BOUNDS.md) prove
that for a Pell unit $x+y\sqrt{D}$ with $x>1$, $y>0$ and odd $x$, every power of index
$n>1$ has an odd prime outside $D$ dividing $y_n$ for the first time.
If every odd prime outside $D$ dividing $y_n$ is at most $P$, this gives
$n \le \lfloor(P+1)/2\rfloor$. Index one requires separate arguments.

The Palomar companion project [Pell indices, smooth neighbors and prime coverage](https://github.com/kenatiod/PellPrimeCoverage)
also asks which primes **must** divide $y_n$. Its [Lean statements](https://github.com/kenatiod/PellPrimeCoverage/blob/main/Challenge.lean)
cover 14 general results, one enumeration and five family theorems.
The enumeration covers all 598 divisors $D$ of the primorial $41\#$
that omit at most three odd primes up to 41.

The tests exclude **325 parameters at index one**. For **61 of those 325**,
they exclude every positive index. The other 273 measure the limits of these tests.
The independent order-13 classification above already excludes pairs for
all 598 parameters at that order. The companion project shows how prime
coverage can rule out indices before computing large fundamental units.

### Track 0 and A403173 (December 22)

The [A403173 proof](docs/A403173_R13.md) bounds the length of a block of consecutive composites by four in
every prime gap when the entire prime-complete product has greatest prime
factor at most 41. The cutoff applies to the product, regardless of the gap
index. This proof uses `native_decide` for finite checks. The unrestricted
conjecture remains open.

## Other results and open questions

| Claim | Current status |
| --- | --- |
| Finite consecutive smooth-pair set for any finite prime support | Proved in attributed source from external Størmer PR #42040; vendored with attribution; project CI passed (December 3, 2026) |
| Finiteness of prime-complete pairs at fixed order | Lean-checked subset corollary in `PrimeComplete/StormerBridge.lean`; project CI passed |
| Prime-complete code count ≤ 2^r − 1 | **Checked** `primeComplete_ncard_le`, `fullSupportCodeBound_proved`; nonempty odd-coordinate subsets, Størmer injectivity; merged PR #8, [CI #47574169914](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47574169914), standard axioms only |
| OEIS A118478 and A002072 existence/specification lemmas | **Checked** in `Spine.lean`: attained extrema, prime-complete squeeze and wall exclusion |
| A118478(r) > A002072(r) for r > 13 | **Open mathematical conjecture** |
| Eventual Wall under logarithmic separation, X1Z or XYZ | **Checked conditional theorems**: `eventualWall_of_logSeparation`, `eventualWall_of_x1z`, `eventualWall_of_xyz`; [CI #47913783180](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47913783180); standard axioms only |
| Eventual Wall implies A141399 finite; X1Z and XYZ imply a greatest term | **Checked conditional theorems** in `A141399Finiteness.lean`: `A141399_finite_of_eventualWall`, `A141399_finite_of_x1z`, `A141399_finite_of_xyz`, `A141399_has_greatest_of_x1z`, `A141399_has_greatest_of_xyz`; standard axioms only; no specific greatest term |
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
| Lagarias–Soundararajan XYZ with some `κ>1` implies its X1Z specialization | **Lean-checked conditional theorem** `Track1.x1z_of_xyz` in both packages |
| X1Z (`κ>1`, finitely many exceptions) implies A141399 is finite | **Lean-checked conditional theorem** `Track1.finite_of_x1z`; non-effective |
| XYZ implies A141399 is finite | **Lean-checked conditional theorem** `Track1.finite_of_xyz`; independent CI passed Dec 3, 2026; **does not prove terminal value** |
| Exact pair catalogue for 1 through 633555 | **Checked finite certificate** `Track0.finite_pair_catalogue` (compiled decision procedure) |
| Triple/quadruple and symmetric-product classifications | **Checked conditional theorems**, terminal bound plus finite catalogue |
| Forced extension and least-endpoint/crossing dichotomy | **Checked** `required_extension`, `forced_dichotomy`, `crossing_iff_no_candidate` |
| Universal forced crossing iff long composite-block exclusion | **Checked equivalence**, `forced_iff_composite_exclusion`; neither side proved universally |
| Universal one-step exclusion | **Disproved** by start 1330, next prime 1361 |
| Universal two-step or forced exclusion | **Open** `TwoStepExclusion`, `ForcedExclusion` |
| A403173(r) ≤ 4 for all positive r iff forced exclusion | **Checked equivalence** `A403173_le_four_iff_forcedExclusion` |
| Terminal pair bound implies forced exclusion | **Open** `TerminalImpliesForcedExclusion`; equivalence with conditional A403173 bound checked |
| Surányi and Hickerson short-block finite audits | **Checked** `short_single_audit`, `finite_multiset_certificate` (compiled decision procedures) |
| Surányi and Hickerson global classifications | **Checked conditional theorems** `suranyi_of_forced_exclusion`, `hickerson_of_forced_exclusion`; terminal and forced exclusion required |
| Block binomial factorization and primes greater than block length | **Checked** `Track0.block_eq_factorial_mul_choose`, `Track0.large_prime_divides_choose`; [CI #47562727980](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47562727980) |
| Every factorial of index at least two is FEF | **Checked** `factorial_factorization_antitone`, `factorial_factorization_eq_one`, `factorial_fef`, `factorialFEF_proved` by Legendre and Bertrand; [CI #47563062566](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47563062566) passed; standard axiom audits |
| Composite block length and upper prime-factor bound | **Checked** `composite_block_length_bound` (k+2 ≤ n) and `composite_interval_twice_G_le` (2G ≤ endpoint); [CI #47563767535](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47563767535) passed |
| Sylvester–Schur and basic composite restrictions | **Checked** `sylvester_schur_proved`, `sylvester_schur_binomial_proved`, `basic_composite_restrictions_proved`; attributed external proof from Mathlib PR #39251, merged in project PR #5. [Combined audit #47567968025](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47567968025): standard axioms only. Does not prove long-block exclusion. |
| Arithmetic and logarithmic Square Root Squeeze | **Checked** `sqrt_squeeze_iff`, `log_sqrt_squeeze_iff`, `log_mean_gap_divisor_bound` |
| Positive exponent lattice squeeze and normalized unit-gap equivalence | **Checked** `exponent_lattice_squeeze_iff`, `logarithmic_unit_gap_iff`, `log_energy_unit_gap_iff` |
| Convergent lattice generating function, finite region, Rankin bounds | **Checked** `generating_function`, `mass_region_finite`, `rankin_inequality`, `rankin_optimized`, `prime_rankin` |
| Dimensional recurrence and strict decrease from prime 11 | **Checked** `dimensional_recurrence`, `targetBudget_strict_decrease` |
| Aggregate Red Queen super-exponential decay and logarithmic budget bounds | **Checked** `targetBudget_superexponential`, `log_targetBudget_bounds` |
| log P_r ~ r log r, log W_r / (r log r) → −1/2 | **Checked** `primorialLog_asymptotic`, `targetBudget_log_asymptotic` |
| Uniform arithmetic lattice exclusion / no reentry | **Open**; the aggregate width budget is not a deterministic hit count |
| Polynomial-generator generalization | **Open mathematical conjecture** |
| Formal equivalence of `Brocard.PairPrimeComplete` with indexed `primeComplete` | **Checked** `pairPrimeComplete_iff_exists_order`, `pairPrimeComplete_iff_unique_order`; unique positive order |

**No claim of a completed proof of the wall or of termination is made.**
The Brocard result is a genuine proved **implication**: the terminal bound remains
an explicit hypothesis and is not supplied by an axiom or proved here.

The Brocard source uses a prime-divisor characterization of prime-completeness:
`PairPrimeComplete k` means that for some integer bound `b ≥ 2`, a prime
divides `k(k+1)` if and only if it does not exceed `b`. Its exact bridge
to the earlier `primeComplete r k` definition is now verified in `Spine.lean`.

[Successful Brocard CI build (December 3, 2026)](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47120633355).

A passing build only verifies declarations without `sorry`/external axioms
under the pinned dependency. Reviewers should check all dependencies and
run `#print axioms` on theorems of interest.

## Historical verification record through December 7, 2026

The following entries describe the state at each milestone. Later results
above supersede the earlier lists of outstanding work.

The earlier foundation PRs #1–#6 are merged into `main`. Hardened CI and Sylvester–Schur passed their combined pre-merge verification. See [AXIOM_AUDIT.md](AXIOM_AUDIT.md) and [SYLVESTER_SCHUR.md](SYLVESTER_SCHUR.md).
The integrated source milestone passed [CI #47471134607](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47471134607) at `9e09a6b`; the independent xyz package passed [CI #47127818613](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47127818613). See Actions for verification of the combined main commit.

### External foundation

[Burns and Bajaj, Mathlib PR #42040](https://github.com/leanprover-community/mathlib4/pull/42040),
closed unmerged. We vendor its Størmer file from commit
`4fa662b836fcb34933306d69b4842b6a7673542f`, pin Mathlib to the reachable
master merge-base `6c5a9081e9b704f0d366214e1fd5e68e1538a4b2`,
and use Lean `v4.33.0-rc1`.

The file `PrimeComplete/External/Stormer.lean` is reproduced from the upstream
PR with original copyright and author notices intact. Definitions, wrappers,
and targets elsewhere in this repository are our project code.

### Conditional last consecutive primorial product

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
The proof was developed in [merged PR #3](https://github.com/kenatiod/PrimeCompleteLean/pull/3).
This is **not** an unconditional classification of all primorial pairs or
a proof that 633555 terminates A141399. No `sorry` occurs in the module.


### Track 1 conditional finiteness (xyz)

[Track 1 CI pass, December 3, 2026](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47127818613) compiles
[`Track1XYZ/PrimeCompleteX1Z.lean`](https://github.com/kenatiod/PrimeCompleteLean/blob/58edab44c0c16e53bfa3145c456ba6c61da02396/Track1XYZ/PrimeCompleteX1Z.lean)
using Lean `v4.36.0-rc2` and Mathlib commit `a151a9c`, in its
own pinned Lake package. The original Størmer/Brocard package remains
on Lean `v4.33.0-rc1`.

The original source, from Ken's November 2026 Track 1 work, uses no
`sorry` for its proof theorems; `#print axioms` reports only
`propext`, `Classical.choice`, and `Quot.sound`.

The statement accepts `Track1.XYZ` explicitly, an **unproved**
finiteness-half conjecture with a smoothness exponent strictly
greater than one. The conclusion is *finiteness* of prime-complete
consecutive pairs, with no explicit bound on their terminal value.
A direct formal equivalence with the order-indexed predicate
`PrimeComplete.primeComplete` remains to be added.

### Integrated verification and trust

The [December 7 integrated source build](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47471134607) completed 8,704 Lake jobs, including all Track 0 modules, Squeeze, LatticeCounting, LatticeDecay and PrimorialGrowth. Principal symbolic axiom audits list only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx`. The finite certificates using `native_decide` have additional compiled computation trust dependencies. Consult their own audits. The independent xyz package retains its own toolchain and CI. Both packages are now present on main; they do not yet share a Lean import graph.

The hardened combined CI at `06d4317` passed [root #47567968025](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47567968025) (8,722 Lake jobs; 94/94 audits) and [xyz #47567967904](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47567967904) (5,770 jobs; 7/7 audits). Of 101 audited declarations, 86 have only standard axioms and 15 have explicitly approved compiled-decision dependencies. All checker tests passed. Final merged commit `065cbab` retains the two pins.

### Wall-to-terminal spine (merged PR #7)

At `2c01894`, [root CI #47572576312](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47572576312) audited 118/118 declarations and [xyz CI #47572576340](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47572576340) audited 7/7. All 24 new spine theorems use standard axioms only. Merged as `2d2cf6c`. `terminalPairBound_of_wall` requires both the wall conjecture and `SmallOrderCertificate`; neither is proved here. Under the wall, the terminal bound is equivalent to that finite-order certificate.

### Full-support code bound (merged PR #8)

At `f977418`, [root #47574169914](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47574169914) passed 126/126 audits and [xyz #47574169946](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47574169946) passed 7/7. All eight new declarations use standard axioms only; merged as `eb091ed`. The cardinality bound is unconditional but is not global finiteness or a proof that unused codes cannot occur.

### Track 1 interoperability (merged PR #9)

At `c7a2b1e`, [root #47576032151](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47576032151) passed 148/148 audits and [xyz #47576032096](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47576032096) passed 7/7. All 22 new declarations use standard axioms only; merged as `8abce30`. The main import graph now includes `PrimeComplete.Track1.X1Z` with a project-local greatest-prime-factor interface, general predicate equivalence, unique-order characterization, and the weaker logarithmic separation sufficient condition. The independent package remains a reference; its toolchain is unchanged.

### Compact v7 checker (merged PR #11)

At `d12ce0f`, [root #47579313751](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47579313751) passed 173/173 audits; [xyz #47579313780](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47579313780) passed 7/7. Merged as `7d75416`. All 502 compact pilot rows through order eight were verified, with standard-only general soundness and the explicitly approved native decision for the finite pilot. The support table covers orders through 18; the full archive remains to be verified. PR #15 subsequently verified orders 1–13.

### Per-order certificate infrastructure (merged PR #12)

At `ba84b00`, [root CI #47589690804](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47589690804) passed 183/183 principal audits and 8/8 generated fixture audits; [xyz CI #47589690792](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47589690792) passed 7/7. Merged as `8a13bb0`. All ten new general declarations are standard-only. Actual order-13 certificate verification was completed in PR #15 (see below).

### Production A141399 conditional closure (PR #15)

See [mathematical note](docs/A141399.md) and [verification record](docs/evidence/README.md). The production and headline audits passed in CI #47695213141. This supersedes the previously outstanding finite-order obligation. The Wall and unconditional termination remain open.

### Eventual Wall (PR #16)

At `f8372b6`, [root CI #47913783180](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47913783180) passed 212/212 principal audits and 8/8 generated fixture audits. All seven new eventual-Wall declarations have only standard Lean axioms. The independent xyz workflow also passed. See [EVENTUAL_WALL.md](docs/EVENTUAL_WALL.md). The Wall from order 14 remains unproved. The subsequent eight shared-set and finiteness/greatest-element declarations passed at `78b4226` and `cc3b7b5`: [integrated CI #47917639840](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47917639840) audited 220/220 principal declarations and 8/8 fixture declarations. All fifteen PR #16 theorem declarations use only standard axioms. [Production regression #47917519051](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47917519051) verified 16,369 rows in 260 chunks and passed 288/288 production and 6/6 headline audits at `78b4226`. The shared A141399 definition is unchanged mathematically. The two-track position statement is in the main README.
