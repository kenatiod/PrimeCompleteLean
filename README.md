# PrimeCompleteLean

**PrimeCompleteLean is a human–AI mathematical research collaboration between
Ken Clements and ChatGPT (OpenAI, GPT-6).** We are exploring prime-complete
products of consecutive integers and formalizing the relevant mathematics in
Lean 4. Our longer-term aim is a rigorously checked proof—or a counterexample—
for a conjectured inequality involving two OEIS sequences, and to formalize its
conditional consequences for classical factorial and primorial equations.

This is deliberately a *collaborative* project. Neither the mathematical
investigation nor its Lean development should be attributed to Ken or to
ChatGPT working alone.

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
greater than 8. Extensive computation supports this, but computation of
many cases does **not** constitute a proof of the infinite assertion.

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
The remaining finite orders require separate certification.

A related sequence,
**[A002071](https://oeis.org/A002071)**, counts consecutive smooth pairs,
while **[A141399](https://oeis.org/A141399)** records prime-complete
consecutive-pair starting values.

## Track 1: a conditional finiteness theorem from xyz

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
is in [draft PR #2](https://github.com/kenatiod/PrimeCompleteLean/pull/2).
[Dedicated CI passed on December 3, 2026](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47127818613);
`#print axioms` reported only standard Lean/Mathlib axioms, not
`sorryAx`.

This Track 1 package is independently pinned to **Lean v4.36.0-rc2** and
Mathlib commit `a151a9c`, matching the previously checked source from
Ken's November 2026 `Track1_v40.tex`. It does not change the pinned
Størmer/Brocard toolchain. See
[TRACK1_XYZ.md](https://github.com/kenatiod/PrimeCompleteLean/blob/track1/xyz-finiteness/TRACK1_XYZ.md)
for the assumptions, derivation, and limits.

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
resides in [draft PR #1](https://github.com/kenatiod/PrimeCompleteLean/pull/1),
not yet in the `main` branch.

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
The source is in [draft PR #3](https://github.com/kenatiod/PrimeCompleteLean/pull/3),
not yet merged into `main`.

### Surányi's factorial-product equation (Erdős Problem #373)

For a nontrivial solution of

```text
a! b! = c!,       1 < a < b < c-1,
```

put `k = c-b ≥ 2`. Division by `b!` yields

```text
a! = (b+1)(b+2)⋯c.
```

The right-hand side must be prime-complete, because the left-hand side is a
factorial. **Each integer in that block must also be composite**: a prime
term `q > b` would divide the block but could not divide `a!`, as
`a < b < q`.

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
exclusion, plus certification of the finite checks. Neither needed infinite
assertion has yet been established in this project. Related reductions
extend to the Surányi–Hickerson problem of products of multiple factorials.
See [Erdős Problem #373](https://www.erdosproblems.com/373).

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

We expect *both* sides to challenge the other's reasoning. We do not treat
an attractive heuristic as a theorem, nor an AI-produced argument or
successful numerical search as a proof. A formally checked result still
requires trustworthy definitions, carefully examined assumptions, and
review of its dependencies.

The point of the collaboration is not simply to obtain an answer. We want
to understand why patterns appear in the natural numbers, and to make that
understanding communicable and independently checkable.

## Lean 4 approach

Our formalization program has four connected targets:

1. **The smooth-pair wall.** Define A118478 and A002072 precisely;
   establish finiteness and maximum/minimum specifications; and state
   the inequality for all `r > 13` as an explicit open conjecture.
2. **The prime-complete specialization.** Reuse Størmer's exponent-code
   machinery and seek the proposed bound of `2^r − 1` on the number of
   prime-complete consecutive pairs at fixed order.
3. **Conditional consequences.** Formalize the finite reductions for
   Brocard's equation and the consecutive-primorial equation under an
   explicit terminal-value hypothesis; keep the independent composite-block
   assumption visible in the Surányi reduction.
4. **The wider conjecture.** Explore what can be said about prime-complete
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

**The wall, the terminal-value claim, the long composite-block exclusion,
and the polynomial-generator generalization are open.**
The initial Lean modules are under review in
[draft PR #1](https://github.com/kenatiod/PrimeCompleteLean/pull/1).
That work introduces definitions and proof infrastructure; it does not
claim to establish either conjecture.

See the branch's `PROOF_STATUS.md` for a claim-by-claim account,
including which results are imported, which have been checked, and which
are proposed. A GitHub Actions build is useful evidence of successful
elaboration, but not a substitute for examining the statements, imported
axioms, or the mathematical interpretation of definitions.

Independent mathematical critique, Lean review, counterexamples, and
corrections are welcome. We intend this public repository to be an
honest, reproducible record of a human–AI investigation—including
discarded approaches and corrected mistakes.

## License

Project-authored code is released under Apache-2.0. Source imported
from other authors retains its copyright and attribution requirements.
