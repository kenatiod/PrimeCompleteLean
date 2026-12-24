# PrimeCompleteLean

**PrimeCompleteLean is a human–AI mathematical research collaboration between
Ken Clements and ChatGPT (OpenAI, GPT-6).** We are exploring prime-complete
products of consecutive integers and formalizing the relevant mathematics in
Lean 4. Our longer-term aim is to prove or refute the terminal-value conjecture for
OEIS A141399, investigate the stronger conjectured inequality between
A118478 and A002072, and formalize the conditional consequences for
classical factorial and primorial equations.

The December 10 milestone also received independent review and constructive assistance from Claude Opus 5.5 (Anthropic); see the collaboration credits below.

This is deliberately a *collaborative* project. Neither the mathematical
investigation nor its Lean development should be attributed to Ken or to
ChatGPT working alone.

## The relationship between our two research tracks

Our research addresses two distinct questions concerning OEIS A141399:

- **Does a final term exist?**
- **Is 633555 that final term?**

Track 1 approaches the first question analytically, connecting the finiteness
of A141399 to the Lagarias–Soundararajan xyz conjecture and its specialization,
x1z, to consecutive integers.

Track 2 approaches the second question through the conjectured separation
between A118478 and A002072, which we call the **Wall**. Its finite-order
obligations have been discharged through exhaustive Pell equation certificates
verified in Lean.

The two tracks are connected by the eventual-Wall result: conditional on
x1z, there exists an order R beyond which A118478(r) > A002072(r) holds
permanently. This provides a rigorous conditional explanation of the markedly
different logarithmic growth rates observed in our computational research.

The onset of permanent separation remains undetermined. However, we have
formally verified that if the Wall holds for every r > 13, then A141399
consists of exactly its 28 currently known terms, with greatest term 633555.

**Track 1 establishes why there should eventually be a permanent Wall.
Track 2 establishes exactly what follows if that permanent Wall begins
where our computations suggest it does.**

Together, these results transform the question of termination from an extensive
computational search into a structured mathematical research program with
precisely identified hypotheses, verified consequences, and remaining open
problems.

Neither track currently provides an unconditional proof of termination.
The integrated R13 milestone below now replaces the open Wall premise
by a single explicit effective x1z envelope above greatest prime 41.
See the [eventual-Wall proof](docs/EVENTUAL_WALL.md), the earlier
[Wall-conditional closure](docs/A141399.md) and the [R13 closure](docs/R13_CLOSURE.md).

## Track 2 structural milestone — December 18, 2026

The Palomar companion project [Pell indices, smooth neighbors and prime coverage](https://github.com/kenatiod/PellPrimeCoverage)
uses required prime divisors to restrict possible Pell indices. Its Lean
proofs illustrate the method on 598 order-13 parameters. See the
[year-end proof status](PROOF_STATUS.md) for how these tests relate to
the independent classification through order 13.

**Specialized unconditional Carmichael–Lehmer theorem.** For every positive
Pell unit f with f.x > 1, f.y > 0 and f.x odd, every index n > 1 has an
odd unramified primitive divisor of the y-coordinate. This removes the
primitive-existence hypothesis in the divisor matching and gives, for
any smooth Pell power with external odd-prime support Q,

- an injective assignment of every divisor d > 1 of n to a prime q in Q
  with d dividing (q - (D/q))/2;
- τ(n) - 1 ≤ |Q|;
- n ≤ floor((P+1)/2) for n > 1 if all q in Q are at most P.

The upper bounds require smoothness, not complete prime coverage.
They do not bound fundamental units at index 1, and do not give
unconditional finiteness or closure of A141399. The earlier
character-matrix branch exclusion uses the separate required-prime
coverage hypothesis.

See the [Pell index bounds and milestone record](docs/TRACK2_PELL_INDEX_BOUNDS.md)
for the proof structure, precise hypotheses, and local verification instructions,
and [CarmichaelPell.lean](PrimeComplete/Track2/CarmichaelPell.lean) for the
formal statements. The [focused check at 86e7bcc](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50416920649)
passed with 102 audited declarations and no `sorryAx`. Claude independently
reviewed the mathematics and source diff; this is not a full production
certificate replay.

## Latest production-closure milestone — December 17, 2026 (R13)

**Kernel-verified conditional closure under a single explicit effective x1z
hypothesis.** For every positive integer m with P equal to the greatest
prime factor of m(m+1) and P > 41, assume

    log m <= (67/20) P^(2/3) - 27/2.

Under this hypothesis, A141399 consists of exactly the 28 known starts,
has cardinality 28, and has greatest element 633555.
The Wall is no longer an additional hypothesis. This is not an
unconditional proof. Exhaustive external Pell evidence supports the
envelope for greatest primes 43, 47, 53 and 59 (not Lean verification
of the premise); the envelope above 59 remains conjectural.

All nine CI workflows passed at
[cf9d1b3](https://github.com/kenatiod/PrimeCompleteLean/commit/cf9d1b3191575f6a3a87239075821649b052d41f);
the [complete assembly run 49971859839](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/49971859839)
compiled and independently replayed the three headline theorems with only
the three standard Lean axioms. The large CRT leaf files had already passed
independent replay in the pinned distributed runs; the milestone reused
those exact files and checked the upper assemblies and final closure.
Claude Opus 5.5 independently reviewed the closure and confirmed the
unchanged proof-source dependencies of all four historical block runs.

- [Mathematical statement and order coverage](docs/R13_CLOSURE.md)
- [Independent R13 reproduction instructions (macOS, Linux, Windows)](reproduce/r13/README.md)
- [Fixed milestone release and evidence archive](https://github.com/kenatiod/PrimeCompleteLean/releases/tag/A141399-R13-closure-v1)
- [Detailed verification record](docs/evidence/r13-closure-2026-12-17.md)

## Earlier verified milestone — December 10, 2026

**Unconditional classification through order 13.** The starts in OEIS A141399 whose products have at most 13 distinct prime factors are exactly the 28 known starts. This is a kernel-only theorem, not an assumption or an extrapolation from a finite search.

**Unconditional order gap.** The kernel checks that none of the 28 catalogue products is divisible by 23, the ninth prime. Prime-completeness then forces each catalogue member to have order at most 8. Combined with the classification through order 13, this unconditionally excludes orders 9–13; any additional A141399 start must have order at least 14. See [`A141399_order_gap`](PrimeComplete/OEIS/A141399Kernel.lean) and [PR #26](https://github.com/kenatiod/PrimeCompleteLean/pull/26).

**Conditional global classification.** If A118478(r) > A002072(r) for every r > 13 (the open Wall conjecture), A141399 is exactly that catalogue, has cardinality 28, and has greatest element 633555.

The principal declarations are [A141399_order_le_13_eq_catalogue and A141399_kernel_closure_of_wall](PrimeComplete/OEIS/A141399Kernel.lean). The complementary Pell and sieve certificates respectively establish a bound through order 13 and classify every start within that bound; neither independently proves the entire result. The reverse inclusion follows from the twelfth primorial cutoff. The equivalence of the OEIS wording “consecutive primes” with our initial-segment definition for consecutive products is also formally proved in [`A141399_eq_consecutivePrimeDivisors`](PrimeComplete/OEIS/A141399Basic.lean) ([PR #25](https://github.com/kenatiod/PrimeCompleteLean/pull/25)).

[Full verification run 48686817372](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/48686817372) passed on [dc3a3de](https://github.com/kenatiod/PrimeCompleteLean/tree/dc3a3de29b826b01f998be9872cbaa4d4fe48b23), merged in [PR #23](https://github.com/kenatiod/PrimeCompleteLean/pull/23). The audit checked 810 Pell and 14 assembly declarations, with zero native-computation dependencies in those audits. The headline declarations use only `propext`, `Classical.choice` and `Quot.sound`. The [December 11 full kernel verification](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/48838592589) subsequently checked 810 Pell and 20 assembly declarations with zero native-computation dependencies, including the new order-gap corollaries. Other library theorems still use `native_decide`; kernel-only status applies to the audited dependency chain, not the entire repository.

See [the mathematical note](docs/A141399.md), [kernel reproduction](KERNEL_PELL.md) and [verification evidence](docs/evidence/README.md). Independent review by Claude Opus 5.5 found no mathematical gap in the headline results. At that earlier milestone further independent kernel replay and source hardening remained outstanding; subsequent verification is reported above. Unconditional global termination remains open.

## Earlier verified milestones — December 6–7, 2026

**Eventual Wall under x1z or xyz is Lean-verified.** The integrated build
and audit at [commit f8372b6](https://github.com/kenatiod/PrimeCompleteLean/commit/f8372b606f8cf2361dd442193427c25a744fccb3)
passed [CI #47913783180](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47913783180).
All seven new theorems use standard Lean axioms only. The eight explicit
OEIS termination and greatest-element declarations also passed the
[220/220 principal axiom audit](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47917639840); the
[full production regression](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47917519051) passed 288/288 certificate
and 6/6 headline audits. See
[the mathematical exposition](docs/EVENTUAL_WALL.md).



**Conditional completeness of OEIS A141399 is Lean-verified.** Assuming
A118478(r) > A002072(r) for every r > 13, A141399 has exactly 28 terms
and greatest term 633555. The finite-order obligation is discharged by
16,369 production Pell certificates; the final theorem and axiom audit
passed [CI #47695213141](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47695213141).
The Wall itself remains open. See the [mathematical note](docs/A141399.md),
[verification record](docs/evidence/README.md) and
[cross-platform reproduction instructions](reproduce/README.md).
End-to-end local verification on macOS, Linux and native Windows has
been reported by Ken Clements (December 6–7, 2026).

## Earlier verified milestone — December 4, 2026

**The full integrated Lean build passed** ([GitHub Actions run #47471134607](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47471134607))
at commit [`9e09a6b`](https://github.com/kenatiod/PrimeCompleteLean/commit/9e09a6b3666b6d155f75b0569cb5e89a205c43f3).
Lake completed 8,704 build jobs, including the new Track 0, logarithmic
squeeze, lattice-counting, dimensional-decay and asymptotic modules.
The source was developed in [merged PR #4](https://github.com/kenatiod/PrimeCompleteLean/pull/4), stacked
on PRs #3 and #1. The independent conditional xyz package was merged in PR #2.

**This is not a proof of termination of A141399.** The new results quantify
the shrinking-target mechanism rigorously; exclusion of actual full-support
lattice points uniformly in order remains open. All four development pull requests are now merged into `main`, with
both independently pinned packages and CI workflows. The verified source
commit above remains a reproducible milestone; see Actions for combined
main verification.

## The mathematical problem

A positive integer is **prime-complete** if its distinct prime factors are
exactly the primes from 2 through its greatest prime factor.

For consecutive positive integers `m` and `m+1`, let
`p₁ = 2, p₂ = 3, …, pᵣ` denote the first `r` primes and
`Pᵣ = p₁⋯pᵣ` their primorial. The product `m(m+1)` is
prime-complete **of order `r`** when

```text
rad(m(m+1)) = Pᵣ .
```

Here `rad(n)` is the product of the distinct primes dividing `n`.

An intriguing known example is

```text
633555 × 633556
```

whose product is prime-complete of order 8 (with greatest prime factor 19).
We conjecture that no prime-complete consecutive pair occurs at any order
greater than 8. The kernel classification through order 13 and exclusion of orders 9–13 are now proved. Independent arithmetic finds that the maximum order in the catalogue is 8; the kernel proves the upper bound of 8. The infinite assertion remains open.

### The proposed wall between two OEIS sequences

For each positive order `r`, define:

- **[A118478](https://oeis.org/A118478)**: the least positive integer `m`
  for which `Pᵣ` divides `m(m+1)`.
- **[A002072](https://oeis.org/A002072)**: the greatest positive integer
  `m` for which both `m` and `m+1` have no prime factor larger than
  `pᵣ` (a consecutive `pᵣ`-smooth pair).

Our principal **open wall conjecture** is

```lean
∀ r : ℕ, 13 < r → A002072 r < A118478 r
```

If established, this would exclude prime-complete consecutive pairs at
those orders. It is stronger than the direct claim of nonexistence: the
two sets may have overlapping numerical ranges without sharing a member.
The remaining finite orders have now been certified through order 13.

A related sequence,
**[A002071](https://oeis.org/A002071)**, counts consecutive smooth pairs,
while **[A141399](https://oeis.org/A141399)** records prime-complete
consecutive-pair starting values.

## Track 1: conditional finiteness and eventual Wall from xyz

We have a **machine-checked conditional proof** that A141399 is finite,
assuming the required finiteness half of the
[Lagarias–Soundararajan xyz conjecture](https://jtnb.centre-mersenne.org/item/JTNB_2011__23_1_209_0/),
with some smoothness exponent `κ > 1`. This is **qualitative finiteness,
not a proof that 633555 is the last term**.

The key specialization (`X1Z`) asserts that for some real `κ > 1`,
there are only finitely many positive integers `m` with

```text
P⁺(m(m+1)) < (log(m+1))^κ,
```

where `P⁺` denotes the greatest prime factor. For a prime-complete
product, a primorial divisibility argument and a Mathlib Chebyshev bound
give

```text
P⁺(m(m+1)) ≤ (4 / log 2) × log(m+1)
```

once the greatest prime factor is sufficiently large. Since `κ > 1`,
the powers of the logarithm eventually grow faster than this bound.
Thus all sufficiently large prime-complete products would be among the
finitely many `X1Z` exceptions. The full `XYZ` hypothesis implies
`X1Z` by taking the primitive triple `(m,1,m+1)`.

**Lean 4 result:** `Track1.finite_of_xyz (h : XYZ)` proves
`{m : ℕ | Track1.PrimeComplete (m*(m+1))}.Finite`, with `XYZ`
passed as an explicit, unproved hypothesis.
The [source file](https://github.com/kenatiod/PrimeCompleteLean/blob/58edab44c0c16e53bfa3145c456ba6c61da02396/Track1XYZ/PrimeCompleteX1Z.lean)
is in [merged PR #2](https://github.com/kenatiod/PrimeCompleteLean/pull/2).
[Dedicated CI passed on December 3, 2026](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47127818613);
`#print axioms` reported only standard Lean/Mathlib axioms, not
`sorryAx`.

The integrated Track 1 module [X1Z.lean](PrimeComplete/Track1/X1Z.lean)
uses the main Lean/Mathlib pins and the common pair predicate. Its
[EventualWall.lean](PrimeComplete/Track1/EventualWall.lean) extends the
argument to eventual strict separation of the OEIS extrema. The shared
[OEIS finiteness module](PrimeComplete/OEIS/A141399Finiteness.lean)
connects eventual Wall to finiteness and existence of a greatest term
(all eight new declarations passed CI). No production certificates are needed
for these symbolic implications.

The separate Track 1 package is independently pinned to **Lean v4.36.0-rc2** and
Mathlib commit `a151a9c`, matching the previously checked source from
Ken's November 2026 `Track1_v40.tex`. It does not change the pinned
Størmer/Brocard toolchain. See
[TRACK1_XYZ.md](https://github.com/kenatiod/PrimeCompleteLean/blob/track1/xyz-finiteness/TRACK1_XYZ.md)
for the assumptions, derivation, and limits.

## Track 0: consecutive blocks, forced extension and A403173

Track 0 studies what prime-completeness forces upon consecutive blocks.
Let `M(n,x) = n(n+1)⋯x`, let `q` be the next prime after a composite
starting value `n`, and start at `x = n+4`. For a prime `p`, define
its first landing point at or after `n`, and the required endpoint:

```text
landing(n,p) = p ceil(n/p)
G(n,x) = greatest prime factor of M(n,x)
R(n,P) = max { landing(n,p) : p prime, p ≤ P }
```

The forced-extension iteration replaces `x` by
`max(x,R(n,G(n,x)))` until it crosses `q` or becomes stationary.
A prime-complete extension must include every required landing point.
The verified dichotomy says that for an eligible start, crossing the next
prime is equivalent to the absence of any prime-complete block of length
at least five starting there; a stationary endpoint below that prime
is the least admissible prime-complete endpoint.

The universal crossing claim is equivalent to composite-block exclusion.
The proposed universal one-step criterion is false: starting at 1330,
the endpoints are 1334, 1353, 1983, with next prime 1361. The
universal two-step criterion is stronger than crossing and remains open.

The new sequence [A403173](https://oeis.org/A403173) records the maximum
length of a prime-complete all-composite consecutive block inside the
r-th prime gap (zero if none exists). The Lean theorem
`A403173_le_four_iff_forcedExclusion` proves the unconditional equivalence

```lean
(∀ r : ℕ, 0 < r → A403173 r ≤ 4) ↔ ForcedExclusion
```

The proposed cross-track bridge
`TerminalImpliesForcedExclusion := Brocard.TerminalPairBound → ForcedExclusion`
is **open**. Its equivalence to the conditional A403173 bound has been
proved, not the bridge itself.

The finite catalogue has also been certified: precisely the 28 listed
pair starts occur in the interval 1 through 633555. The pair catalogue
and exact finite triple/quadruple filters give conditional global
classifications of three- and four-factor products (13 and 7 starts,
respectively), **assuming the terminal pair bound**. The numerical
catalogue in the older Track 0 implementation, short single-factorial and factorial-multiset audits use
`native_decide`; these are compiled decision procedures. The newer kernel sieve independently of Pell establishes the finite pair catalogue without native computation and is used in the December 10 headline theorems.

| Verified source (pinned commit) | Main result |
| --- | --- |
| [Support.lean](https://github.com/kenatiod/PrimeCompleteLean/blob/9e09a6b3666b6d155f75b0569cb5e89a205c43f3/PrimeComplete/Track0/Support.lean) | Prime support, triple/quadruple and symmetric-product reductions |
| [ForcedExtension.lean](https://github.com/kenatiod/PrimeCompleteLean/blob/9e09a6b3666b6d155f75b0569cb5e89a205c43f3/PrimeComplete/Track0/ForcedExtension.lean) | Required extension, least fixed point or crossing, missing-prime threshold |
| [Catalogue.lean](https://github.com/kenatiod/PrimeCompleteLean/blob/9e09a6b3666b6d155f75b0569cb5e89a205c43f3/PrimeComplete/Track0/Catalogue.lean) | Finite pair catalogue; conditional classifications |
| [Factorials.lean](https://github.com/kenatiod/PrimeCompleteLean/blob/9e09a6b3666b6d155f75b0569cb5e89a205c43f3/PrimeComplete/Track0/Factorials.lean) | Factorial-block reductions; conditional Surányi theorem |
| [Multisets.lean](https://github.com/kenatiod/PrimeCompleteLean/blob/9e09a6b3666b6d155f75b0569cb5e89a205c43f3/PrimeComplete/Track0/Multisets.lean) | Complete bounded enumeration; conditional Hickerson theorem |
| [Structural.lean](https://github.com/kenatiod/PrimeCompleteLean/blob/9e09a6b3666b6d155f75b0569cb5e89a205c43f3/PrimeComplete/Track0/Structural.lean) | Cofactor criteria, prime support and selected FEF lemmas |
| [A403173.lean](https://github.com/kenatiod/PrimeCompleteLean/blob/9e09a6b3666b6d155f75b0569cb5e89a205c43f3/PrimeComplete/Track0/A403173.lean) | Gap-length definition and equivalences |

## Track 2: the arithmetic and logarithmic Square Root Squeeze

Ken's original Square Root Squeeze expresses exponent quantization as
a shrinking-target problem. For positive integers `k`, put
`A = k+1/2` and `G = sqrt(k(k+1))`. The exact identities and bounds are

$$
A^2-G^2=\frac14,\qquad
A-G=\frac{1}{4(A+G)}<\frac1{8k}.
$$

For positive integer `m` and `k`, the strict interval
`k+1/2-1/(8k) < sqrt(m) < k+1/2` is an **if and only if**
characterization of `m=k(k+1)`, not merely a necessary condition.
Taking logarithms gives an equivalent target for the positive prime-exponent
lattice, where `log sqrt(m) = (1/2) Σ e_i log p_i` and `e_i ≥ 1`.
The actual logarithmic AM–GM gap is

$$
\log A-\log G=\frac12\log\left(1+\frac1{4k(k+1)}\right)
<\frac1{8k(k+1)}\leq\frac1{8P_r}
$$

when the product is prime-complete of order `r`.

There is also a signed exponent formulation. Since the consecutive factors
are coprime, each prime power is assigned entirely to one factor.
For full-support signed integer coordinates `z_i ≠ 0`, define
`H = Σ |z_i| log p_i` and `Λ = Σ z_i log p_i`, corresponding
to `log(ab)` and `log(b/a)` for the two factors. For distinct positive
integer factors, the exact logarithmic unit-gap condition is

$$
|b-a|=1\quad\Longleftrightarrow\quad
e^{H/2}|\Lambda|<1.
$$

The normalized imbalance is at least `sqrt(3)` if the integer gap is at
least two. Equivalently a unit gap has `H/2 + log |Λ| < 0`.
These are deterministic arithmetic equivalences.

The [Squeeze.lean](https://github.com/kenatiod/PrimeCompleteLean/blob/9e09a6b3666b6d155f75b0569cb5e89a205c43f3/PrimeComplete/Track2/Squeeze.lean) module
contains the verified theorems `sqrt_squeeze_iff`,
`log_sqrt_squeeze_iff`, `exponent_lattice_squeeze_iff`,
`log_mean_gap_divisor_bound`, `logarithmic_unit_gap_iff`
and `log_energy_unit_gap_iff`. The ordered-factor Lean statements
use `0 < a < b`; exchanging the factors gives the absolute-value version.
The full-support signed-coordinate description is the mathematical
specialization of those statements, not a separate completed
uniform lattice exclusion theorem.

## Track 1 / Track 2: analytic lattice counting and the Red Queen mechanism

The logarithmic approach makes it possible to quantify both the number of
available exponent configurations and the aggregate narrowing of their
targets. Write `H_r(z) = Σ |z_i| log p_i` for the weighted mass and
`N_r(T)` for the number of full-support signed integer vectors with
mass at most `T`. The infinite series is convergent for real `s > 0`:

$$
Z_r(s)=\sum_{z_i\ne0}e^{-sH_r(z)}
=\prod_{i=1}^{r}\frac{2}{p_i^s-1}.
$$

Rankin's trick gives the unconditional counting inequality

$$
N_r(T)\le e^{sT}Z_r(s).
$$

Using `exp(x)-1 ≥ x` and choosing `s=r/T` gives, for positive `r,T`,

$$
N_r(T)\le\frac{(2eT/r)^r}{\prod_{i=1}^r\log p_i}.
$$

[LatticeCounting.lean](https://github.com/kenatiod/PrimeCompleteLean/blob/9e09a6b3666b6d155f75b0569cb5e89a205c43f3/PrimeComplete/Track1/LatticeCounting.lean)
proves convergence, the product identity, finiteness of the mass-bounded
region, the Rankin inequality, its optimized linear-denominator bound and
the prime specialization. The implementation uses arbitrary positive
coordinate weights first, then the logarithms of consecutive primes;
both sign orientations are counted.

Set `W_r=Z_r(1/2)`, the sum of the logarithmic target half-width bounds
`exp(-H_r(z)/2)` over all full-support signed exponent configurations.
The exact dimensional recurrence is

$$
W_{r+1}=W_r\frac{2}{\sqrt{p_{r+1}}-1}.
$$

The multiplier is below one starting with the introduction of prime 11
(i.e. `W_5 < W_4`), and tends to zero. Thus adding dimensions
eventually reduces the aggregate target budget even after allowing all
new exponents and signs. For every positive `b`,

$$
\lim_{r\to\infty} b^r W_r=0.
$$

This is our **aggregate Red Queen theorem**, proved in
[LatticeDecay.lean](https://github.com/kenatiod/PrimeCompleteLean/blob/9e09a6b3666b6d155f75b0569cb5e89a205c43f3/PrimeComplete/Track1/LatticeDecay.lean)
(`dimensional_recurrence`, `targetBudget_strict_decrease`,
`targetBudget_tail_bound`, `targetBudget_superexponential`).
It also proves

$$
-\tfrac12\log P_r\le\log W_r
\le-\tfrac12\log P_r+r\log 8.
$$

Using Chebyshev's prime-counting bounds and Stirling's factorial bounds
already in the pinned Mathlib (without needing the full prime number theorem),
[PrimorialGrowth.lean](https://github.com/kenatiod/PrimeCompleteLean/blob/9e09a6b3666b6d155f75b0569cb5e89a205c43f3/PrimeComplete/Track1/PrimorialGrowth.lean)
establishes the sharp logarithmic asymptotics:

$$
\lim_{r\to\infty}\frac{\log P_r}{r\log r}=1,
\qquad
\lim_{r\to\infty}\frac{\log W_r}{r\log r}=-\frac12.
$$

These are the verified Lean theorems `primorialLog_asymptotic` and
`targetBudget_log_asymptotic`.

**What remains:** a bound on the attainable logarithmic cancellation
of full-support integer vectors, uniform in dimension, that excludes
all further unit-gap hits. A small sum of widths is not a bound on the
number of deterministic hits, nor an expected count without a justified
distribution model. The aggregate Red Queen theorem does not prove
the arithmetic no-reentry conjecture. Lattice reduction, modular
exponent constraints, Pell parity classes and analytic distribution
estimates are prospective routes to that missing step. Results from any
of Tracks 0, 1 and 2 may constrain the other tracks, but hypotheses
must remain explicit and circular dependencies must be avoided.

## Why the terminal value matters

The **direct terminal-value conjecture** is that `633555` is the largest
positive integer `m` for which `m(m+1)` is prime-complete. This is stronger
than merely asserting that OEIS A141399 is finite: it provides an **explicit
upper bound** from which several related Diophantine problems can be reduced
to exact finite checks.

The following implications were investigated in Ken's earlier work,
including a March 2025 submission to *INTEGERS* (an archival link is not yet included here)
and subsequent Substack articles. **They are conditional arguments, not
unconditional solutions to the classical conjectures.** The terminal-value
hypothesis itself remains open.

### Brocard–Ramanujan equation (Erdős Problem #398)

Consider the equation

```text
a! + 1 = x².
```

For `a ≥ 4`, the factorial is divisible by four, so `x` must be odd.
Write `x = 2m+1`. Then

```text
a! = (x-1)(x+1) = 4m(m+1).
```

Since a factorial is prime-complete and multiplication by four does not
change the prime support of `m(m+1)`, `m` must belong to A141399.
**Assuming the terminal bound `m ≤ 633555`** gives

```text
a! ≤ 4 × 633555 × 633556 = 1605570286320 < 16!.
```

It follows that `a ≤ 15`. Exact checking of these finitely many values
leaves precisely the known solutions
`(a,x) = (4,5), (5,11), (7,71)`.

Thus the stated terminal bound, together with a short finite calculation,
**would prove the Brocard–Ramanujan conjecture**
([Erdős Problem #398](https://www.erdosproblems.com/398)).
Finiteness of A141399 *without a usable numerical bound* would not by itself
supply this particular finite audit.

**Lean formalization of this conditional implication:** The draft branch's
[`PrimeComplete/Brocard.lean`](https://github.com/kenatiod/PrimeCompleteLean/blob/bootstrap/stormer-foundation/PrimeComplete/Brocard.lean)
now contains the **machine-checked** theorem
`PrimeComplete.Brocard.erdos_398_of_terminal`. Given an explicit
`TerminalPairBound` hypothesis that no prime-complete consecutive
product starts above 633555, it proves
`{a : ℕ | ∃ x : ℕ, a.factorial + 1 = x^2} = {4, 5, 7}`.
Separate lemmas establish the reduction to `m ≤ 633555` and
`a ≤ 15`, followed by a Lean-checked finite arithmetic audit.
[CI passed on December 3, 2026](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47120633355).
**The terminal hypothesis itself remains open.** This checked result
resides in [merged PR #1](https://github.com/kenatiod/PrimeCompleteLean/pull/1),
now merged into `main`.

### Last consecutive pair whose product is a primorial

Consider the equation

```text
m(m+1) = Pᵣ,
```

where `Pᵣ` is the product of the first `r` primes. Every primorial is
prime-complete, so every solution has `m` in A141399. Equivalently,
`4Pᵣ+1 = (2m+1)²`.

Under the same terminal bound `m ≤ 633555`, we have
`Pᵣ ≤ 633555 × 633556` and hence `r ≤ 11`, because `P₁₂` already
exceeds this value. A finite perfect-square test for `r = 1,…,11`
gives exactly

```text
(r, m) = (1, 1), (2, 2), (3, 5), (4, 14), (7, 714).
```

The **last** such product is therefore, *conditional on the terminal bound*,

```text
714 × 715 = 510510 = 2 × 3 × 5 × 7 × 11 × 13 × 17 = P₇.
```

This conclusion concerns products *equal* to a primorial, not merely
prime-complete products (whose factors may occur to higher powers).

**Lean-verified conditional maximum:** The theorem
`PrimeComplete.PrimorialPairs.greatest_consecutive_primorial_of_terminal`
in [`PrimeComplete/PrimorialPairs.lean`](https://github.com/kenatiod/PrimeCompleteLean/blob/dc71057d57db2e9dea0f4d3ebdd63d2e93a1c099/PrimeComplete/PrimorialPairs.lean)
proves that `714` is the greatest positive starting value `m` for which
`m(m+1)` equals a primorial. It takes exactly the same explicit
**unproved** `Brocard.TerminalPairBound` hypothesis as the conditional
Brocard theorem. The finite part checks the twelve primorial values with
upper bound below `37` and uses exact adjacent-product gaps, with no
external computational oracle or `sorry`.
[GitHub Actions CI passed on December 3, 2026](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47160080595).
The source is in [merged PR #3](https://github.com/kenatiod/PrimeCompleteLean/pull/3),
now merged into `main`.

### Surányi's factorial-product equation (Erdős Problem #373)

For a nontrivial solution of

```text
a! b! = c!,       1 < a < b < c-1,
```

One could initially allow `1 < a ≤ b < c-1`. The equality case `a = b`
is impossible: if `(a!)² = c!`, both sides have the same greatest prime
factor `q`. The exponent of `q` in `a!` is 1, so its exponent in `(a!)²`
is 2, whereas its exponent in `c!` must be 1. This uses the fact that the
greatest prime factor of any factorial of index at least 2 occurs exactly
once, as established by Bertrand's postulate and formalized in
[`factorial_fef`](PrimeComplete/Track0/Structural.lean). Thus we may require
`a < b` without loss of generality.

Put `k = c-b ≥ 2`. Division by `b!` yields

```text
a! = (b+1)(b+2)⋯c.
```

The right-hand side must be prime-complete, because the left-hand side is a
factorial. **Each integer in that block must also be composite**: a prime
term `q > b` would divide the block but could not divide `a!`, as
`a < b < q`.

Both properties—that the block product is prime-complete and that every
integer in the block is composite—are proved unconditionally in the Lean
theorem [`factorial_block_reduction`](PrimeComplete/Track0/Factorials.lean),
which establishes the more general result for a nonempty product of
factorials whose indices are smaller than the start of the block (with
largest factorial index at least 2).

Here we need **an additional conjectural input**, not just the A141399
terminal bound:

> **Composite-block exclusion:** No product of five or more consecutive
> composite positive integers is prime-complete.

Assuming this exclusion gives `2 ≤ k ≤ 4`. The terminal A141399 bound can
also be used, through support-preserving transformations, to constrain
prime-complete products of three and four consecutive integers. An exact
finite audit of those short blocks then selects the familiar solution

```text
6! × 7! = 10!.
```

Accordingly, the proposed proof of the **Surányi conjecture** depends on
**both** the terminal pair bound **and** the separate composite-block
exclusion. Neither needed infinite assertion has yet been established
in this project; the finite checks have now been certified.

**Lean-checked conditional classification:** `suranyi_of_forced_exclusion`
in [Factorials.lean](https://github.com/kenatiod/PrimeCompleteLean/blob/9e09a6b3666b6d155f75b0569cb5e89a205c43f3/PrimeComplete/Track0/Factorials.lean)
takes the terminal bound, the finite catalogue certificate (now proved),
and the forced-exclusion hypothesis, and concludes `(a,b,c)=(6,7,10)`
under the stated nontriviality conditions. The more specialized
`suranyi_of_exclusion` only requires single-factorial exclusion.

The [Multisets.lean](https://github.com/kenatiod/PrimeCompleteLean/blob/9e09a6b3666b6d155f75b0569cb5e89a205c43f3/PrimeComplete/Track0/Multisets.lean) theorem
`finite_multiset_certificate` completes the finite sorted factorial
representation audit. The verified conditional theorem
`hickerson_of_forced_exclusion` then restricts products of at least two
factorials, with indices at least 2 and largest index at most `c-2`,
to the following four possibilities (allowing repeated factors):

```text
7! 3! 3! 2! = 9!
14! 5! 2!   = 16!
7! 6!       = 10!
7! 5! 3!    = 10!
```

These classifications still require the terminal bound and long-block
exclusion. See [Erdős Problem #373](https://www.erdosproblems.com/373).

### The common principle

Factorials greater than one, primorials, and products of positive factorials
are prime-complete. **Prime-completeness is a necessary condition, not a
sufficient condition**, for a proposed product of consecutive integers to
equal any such expression.

An explicit restriction on prime-complete values of a polynomial generator
therefore converts certain factorial and primorial equations into finite
problems. The strength and scope of the restriction matter: fixed-order
Størmer finiteness alone does not give a global stopping point across all
prime orders.

## A broader polynomial-generator conjecture

Ken's proposed generalization is:

> **Polynomial prime-completeness conjecture.** Let
> `f ∈ ℤ[X]` be a nonzero polynomial of degree at least two, having at
> least two **distinct integer roots**, and not being a nontrivial perfect
> power of another integer polynomial. Then there are only finitely many
> positive integers `n` for which `f(n) > 1` is prime-complete.

The restriction to positive values greater than one avoids the special cases
of zero, one, and negative polynomial outputs. Perfect-power exclusions
reflect the fact that taking a positive power preserves prime support;
for example, `n²` is prime-complete whenever `n` is.

The consecutive product `f(n)=n(n+1)` is the motivating degree-two case;
products of three or more consecutive integers provide higher-degree cases.
This generalization is **a research conjecture, not a theorem**. A density
heuristic or a finite computation does not establish it, and proving the
base case remains our immediate priority.

## Research history and further reading

These connections arose in Ken's longer investigation of factorial equations
and prime-complete products, previously developed with other LLM
collaborators and now pursued with ChatGPT in Lean 4.

### March 2025 INTEGERS submission and the unresolved induction

Ken submitted a manuscript to *INTEGERS* in **March 2025**, not March 2024.
It was rejected after refereeing for several reasons. The principal
mathematical objection concerned an attempted induction: the argument did
**not** establish that, after prime-complete consecutive products of
order `ω = 8`, increasing the number of distinct prime factors could never
produce a further prime-complete consecutive product. The required
no-reentry implication remains unproved.

This is **not a resolved technicality** and must not be cited as a theorem.
Revisiting it is an open direction in **Track 2**, which will require a
new mathematical argument. Lean can test the soundness of proposed steps,
but formalization cannot repair a missing induction step by itself.

The submission also raised a terminology issue. Ken originally proposed
the designation **"pi-complete"**, which was not accepted; subsequent
work has used **"prime-complete"** while developing clearer definitions
and mathematical context. Ken considered resubmitting the conditional
consequences separately, but wanted the terminology and underlying
prime-completeness framework clarified first.

The Brocard, primorial, and Surányi discussions above should therefore
be read as **explicitly conditional reductions**, not as a retroactive
validation of the rejected induction argument. The original referee
reports and submission are not reproduced here.

### Public research notes

Public discussions include:

- [Beyond Binary Claims, Part 4 (November 2024)](https://kenclements.substack.com/p/beyond-binary-claims-mathematical-3d0) — factorial products, prime-factor support and consecutive blocks
- [Beyond Binary Claims, Part 10 (May 2025)](https://kenclements.substack.com/p/beyond-binary-claims-mathematical-3f9) — polynomial generators and the perfect-power exception
- [Beyond Binary Claims, Part 16 (February 2026)](https://kenclements.substack.com/p/beyond-binary-claims-mathematical-2cf) — conditional Surányi–Hickerson reductions
- [On Prime-Complete Products of Consecutive Integers (March 2026)](https://kenclements.substack.com/p/on-primecomplete-products-of-consecutive) — the A141399 landscape and prime-complete support
- [Left to Solve: OEIS A141399](https://lefttosolve.com/p/oeis-a141399) — a separate community formalization of the stronger wall conjecture

These links document the development of the ideas; **proof status is governed
by the explicit assumptions and verification record here**, not by an
informal claim of completion in an earlier account.

## How we collaborate

**Ken Clements** brings the research questions, mathematical intuitions,
conjectures, computational experiments, and decisions about research
direction. His broader investigations of consecutive products, primorials,
smooth neighbors, Pell equations, and OEIS sequences motivate this project.
He also reviews and challenges the resulting arguments and helps determine
what mathematical understanding we are trying to achieve.

**ChatGPT (OpenAI, GPT-6)** is an active research and implementation
collaborator: developing consequences of proposed ideas, testing arguments
for errors or counterexamples, proposing additional mathematical routes,
writing and revising Lean definitions and proofs, and helping organize
reproducible computational and formal checks.

**Claude Opus 5.5 (Anthropic)** independently reviewed the December 10 kernel milestone: it examined the theorem statements, definitions, Pell and sieve soundness, importer, workflow and audit policy; independently recomputed the 28 starts; clarified the Pell divisor-cap argument and the complementary roles of the two certificate systems; and recommended documentation corrections, generated-source hardening, source hashes and independent kernel replay. This review did not constitute an independent kernel replay. Ken Clements originated the research program and directed it; ChatGPT assisted mathematical development, Lean implementation and CI. The attributed Størmer foundation retains its separate author credits.

We expect *both* sides to challenge the other's reasoning. We do not treat
an attractive heuristic as a theorem, nor an AI-produced argument or
successful numerical search as a proof. A formally checked result still
requires trustworthy definitions, carefully examined assumptions, and
review of its dependencies.

The point of the collaboration is not simply to obtain an answer. We want
to understand why patterns appear in the natural numbers, and to make that
understanding communicable and independently checkable.

## Lean 4 approach

Our formalization program has connected targets across all three tracks:

1. **The smooth-pair wall.** Define A118478 and A002072 precisely;
   establish finiteness and maximum/minimum specifications; and state
   the inequality for all `r > 13` as an explicit open conjecture.
2. **The prime-complete specialization.** Reuse Størmer's exponent-code
   machinery and seek the proposed bound of `2^r − 1` on the number of
   prime-complete consecutive pairs at fixed order.
3. **Conditional consequences.** Formalize the finite reductions for
   Brocard's equation and the consecutive-primorial equation under an
   explicit terminal-value hypothesis; keep the independent composite-block
   assumption visible in the Surányi–Hickerson reductions. Certify the finite
   catalogues and audits separately.
4. **Forced extension and the logarithmic lattice.** Use the exact A403173
   equivalence, arithmetic/logarithmic squeeze, Rankin inequality and
   aggregate Red Queen decay to seek cross-track exclusion and effective
   bounds. The uniform arithmetic no-reentry step remains open.
5. **The wider conjecture.** Explore what can be said about prime-complete
   outputs of non-perfect-power integer polynomials with multiple distinct
   integer roots, without treating heuristic growth arguments as proofs.

The first target asserts a stronger separation between smooth-pair maxima
and primorial-divisibility minima; the second targets prime-complete pairs
directly. None of these targets yet proves the infinite tail.

### The Størmer foundation and attribution

We are building on
[Mathlib PR #42040](https://github.com/leanprover-community/mathlib4/pull/42040),
the proposed formalization of **Størmer's theorem on consecutive smooth
numbers** by **Alexander Benjamin Worth Burns and Ravi Bajaj**.
Their work supplies Pell-equation lemmas, a finiteness theorem for
consecutive smooth pairs at a fixed prime support, and exponent-code
machinery.

That pull request was **closed without merging**. It is not part of the
official Mathlib library. Draft PR #1 includes an **attributed local copy**
of its `Stormer.lean` from commit
`4fa662b836fcb34933306d69b4842b6a7673542f` and pins Mathlib itself
to the PR's compatible ancestor commit
`6c5a9081e9b704f0d366214e1fd5e68e1538a4b2`, using Lean
`v4.33.0-rc1`. This avoids assuming the unmerged commit can be retrieved
through an ordinary Mathlib dependency checkout.

These contributors' work is distinct from our collaboration. We retain
their original copyright, attribution, and license notices, and aim to
reproduce and audit the formalization independently.

## Current status and contributing

**The wall, terminal-value claim, long composite-block exclusion,
terminal-to-forced-exclusion bridge, uniform arithmetic lattice exclusion,
and polynomial-generator generalization remain open.**

### December 5 milestone: hardened CI and Sylvester–Schur

Project PRs [#6](https://github.com/kenatiod/PrimeCompleteLean/pull/6) and [#5](https://github.com/kenatiod/PrimeCompleteLean/pull/5) are merged. The [centralized axiom audit policy](AXIOM_AUDIT.md) checks both packages and rejects missing reports, `sorryAx`, and unapproved dependencies. Combined pre-merge CI ([root](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47567968025), [xyz](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47567967904)) passed all 101 audits (86 standard-only, 15 approved native-dependent). Both toolchain pins remain unchanged.

The [attributed Sylvester–Schur dependency](SYLVESTER_SCHUR.md) from Mathlib PR #39251 supplies `Nat.exists_prime_gt_and_dvd_ascFactorial`. `Track0.basic_composite_restrictions_proved` now establishes all three structural restrictions with standard axioms only. The factorial FEF property and ascending-factorial binomial identity are also verified. The wall, terminal-pair bound and universal long-composite-block exclusion remain open.

### Verification record

All four pull requests are merged into `main` in dependency order
(#1, #3, #4, #2), preserving merge ancestry.
The integrated branch uses Lean v4.33.0-rc1 and Mathlib
`6c5a9081e9b704f0d366214e1fd5e68e1538a4b2`; the xyz package
has its independent pin described above.

| Development | Verification |
| --- | --- |
| Størmer foundation and conditional Brocard theorem ([PR #1](https://github.com/kenatiod/PrimeCompleteLean/pull/1)) | [CI #47120633355](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47120633355) |
| Conditional xyz finiteness ([PR #2](https://github.com/kenatiod/PrimeCompleteLean/pull/2)) | [Dedicated CI #47127818613](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47127818613) |
| Conditional last consecutive primorial ([PR #3](https://github.com/kenatiod/PrimeCompleteLean/pull/3)) | [CI #47160080595](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47160080595) |
| Track 0 catalogue, forced extension, factorial and multiset reductions ([PR #4](https://github.com/kenatiod/PrimeCompleteLean/pull/4)) | [CI #47171786569](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47171786569) |
| A403173 and arithmetic/logarithmic squeezes (PR #4) | [CI #47461645612](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47461645612) |
| Lattice counting and Rankin inequality (PR #4) | [CI #47465049366](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47465049366) |
| Integrated build, dimensional decay and sharp asymptotics (PR #4) | [CI #47471134607](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47471134607), commit `9e09a6b`, **passed** |

The principal symbolic squeeze, A403173 equivalence, generating-function,
Rankin, decay and asymptotic theorem axiom audits reported only
`propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.
The finite catalogue and factorial audits additionally use compiled
`native_decide` checks; consult their own dependency audits rather than
assuming the same axiom profile for every theorem. Some minor tactic-style
warnings remain. A green build does not prove conjectures that occur as
explicit hypotheses or defined propositions.

To reproduce the integrated milestone, check out the exact verified commit:

```sh
git clone https://github.com/kenatiod/PrimeCompleteLean.git
cd PrimeCompleteLean
git checkout 9e09a6b3666b6d155f75b0569cb5e89a205c43f3
lake exe cache get
lake build
```

To build both packages on the merged main branch, use separate toolchain
contexts:

```sh
git checkout main
lake exe cache get
lake build
cd Track1XYZ
lake exe cache get
lake build
```

The consolidated [PROOF_STATUS.md](PROOF_STATUS.md), [TRACK0.md](TRACK0.md)
and [TRACK1_XYZ.md](TRACK1_XYZ.md) record the results and outstanding
obligations.
A GitHub Actions build is useful evidence of successful elaboration,
but not a substitute for examining the statements, imported axioms,
or mathematical interpretation of definitions.

Independent mathematical critique, Lean review, counterexamples, and
corrections are welcome. We intend this public repository to be an
honest, reproducible record of a human–AI investigation—including
discarded approaches and corrected mistakes.

## License

Project-authored code is released under Apache-2.0. Source imported
from other authors retains its copyright and attribution requirements.
