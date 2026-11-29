# PrimeCompleteLean

**PrimeCompleteLean is a human–AI mathematical research collaboration between
Ken Clements and ChatGPT (OpenAI, GPT-6).** We are exploring prime-complete
products of consecutive integers and formalizing the relevant mathematics in
Lean 4. Our longer-term aim is a rigorously checked proof—or a counterexample—
for a conjectured inequality involving two OEIS sequences.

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

Our immediate formalization plan has two branches:

1. **The smooth-pair wall.** Define A118478 and A002072 precisely;
   establish finiteness and maximum/minimum specifications; and state the
   inequality for all `r > 13` as an explicit open conjecture.
2. **The prime-complete specialization.** Reuse Størmer's exponent-code
   machinery and investigate the proposed bound of `2^r − 1` on the
   number of prime-complete consecutive pairs at fixed order.

The second branch targets prime-complete products directly; the first
asserts a stronger separation between smooth-pair maxima and primorial
divisibility minima. Neither branch yet proves the infinite tail.

### The Størmer foundation and attribution

We are building on
[Mathlib PR #42040](https://github.com/leanprover-community/mathlib4/pull/42040),
the proposed formalization of **Størmer's theorem on consecutive smooth
numbers** by **Alexander Benjamin Worth Burns and Ravi Bajaj**.
Their work supplies Pell-equation lemmas, a finiteness theorem for
consecutive smooth pairs at a fixed prime support, and exponent-code
machinery.

That pull request was **closed without merging**. It is not part of the
official Mathlib library. Our proposed project setup pins the dependency
to its specific commit
`4fa662b836fcb34933306d69b4842b6a7673542f`
and Lean `v4.33.0-rc1`, rather than claiming those declarations are
available in released Mathlib.

These contributors' work is distinct from our collaboration. We will
retain the original attributions and license notices, and aim to
reproduce and audit the formalization independently.

## Current status and contributing

**The conjectured wall and the order-8 termination claim are open.**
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
