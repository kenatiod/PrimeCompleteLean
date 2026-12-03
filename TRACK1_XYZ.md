# Track 1: finiteness of A141399, conditional on xyz

The module [`Track1XYZ/PrimeCompleteX1Z.lean`](Track1XYZ/PrimeCompleteX1Z.lean) imports Ken
Clements's earlier `PrimeCompleteX1Z.lean`, described in
`Track1_v40.tex` (November 2026). This is a **qualitative finiteness**
result. It does **not** assert that 633555 is the terminal value of A141399.

## Exact unproved assumptions

`Track1.XYZ` asserts the following finite-exception statement:

> There exists a real exponent `κ > 1` such that only finitely many
> primitive positive triples `X+Y=Z` have
> `P⁺(XYZ) < (log Z)^κ`.

Here `P⁺` is the greatest prime factor. This is the part of the
Lagarias–Soundararajan **xyz conjecture** needed for the proof (in a weaker,
existential-exponent form than its commonly conjectured `κ₀=3/2` case).

The specialization `Track1.X1Z` restricts to `Y=1` and asserts that,
for some `κ>1`, there are only finitely many positive `n` with

```text
P⁺(n(n+1)) < (log(n+1))^κ.
```

Neither statement is proved here or introduced as a Lean axiom: theorems
accept them as explicit parameters.

## Proof architecture

1. `x1z_of_xyz`: the primitive triple `(n,1,n+1)` specializes XYZ to X1Z.
2. `primorial_maxPrimeFac_dvd`, `theta_maxPrimeFac_le`: if `n(n+1)`
   is prime-complete, the primorial through its greatest prime factor
   divides the product, so `θ(P⁺) ≤ log(n(n+1))`.
3. `maxPrimeFac_le_log`: a Mathlib Chebyshev lower estimate implies
   `P⁺(n(n+1)) ≤ (4/log 2) log(n+1)` once `P⁺` is large enough.
4. `finite_of_x1z`: for `κ>1`, the growth
   `(log(n+1))^κ` eventually exceeds both the Chebyshev bound and
   any fixed small-prime threshold. Thus every sufficiently large
   prime-complete consecutive pair would be an X1Z exception; there
   are only finitely many.
5. `finite_of_xyz`: compose steps 1 and 4.

The conclusion is the finiteness of
`{n : ℕ | Track1.PrimeComplete (n*(n+1))}`. The direct prime-divisor
definition `Track1.PrimeComplete` says that the product has no missing
primes below its greatest prime factor and has a nonzero even value.
A separate equivalence lemma connecting it to the order-indexed
`PrimeComplete.primeComplete r n` definition is still desirable.

## Limits and provenance

- **Finiteness is not an effective upper bound.** Neither the terminal
  value `633555` nor the wall `A118478(r)>A002072(r)` for *all*
  `r>13` follows from this proof as stated.
- A plain `abc` hypothesis is not substituted for XYZ: the proof
  specifically needs a smoothness exponent strictly greater than 1.
- Track 1 has its **own Lean package** in `Track1XYZ/`, pinned to Lean
  `v4.36.0-rc2` and Mathlib commit `a151a9c425dad802e4e1578282116f26004739b8`,
  which match the archived source. The separate workflow
  `.github/workflows/track1-xyz.yml` checks this package; the existing
  Størmer/Brocard package remains pinned to Lean `v4.33.0-rc1`.
- Mathematical source: Jeffrey C. Lagarias and Kannan Soundararajan,
  [*Smooth solutions to the abc equation: the xyz conjecture*](https://jtnb.centre-mersenne.org/item/JTNB_2011__23_1_209_0/)
  (Journal de Théorie des Nombres de Bordeaux 23, 2011).
- This Track 1 development is part of the ongoing human–AI
  PrimeCompleteLean collaboration; the source file retains its
  original authorship credit to Ken Clements.

## Prospective OEIS comment

After a successful CI check, link to a permanent commit URL for
`PrimeComplete/XYZ.lean` with wording such as:

> Conditional on the finiteness half of the Lagarias–Soundararajan
> xyz conjecture with a smoothness exponent greater than 1, OEIS
> A141399 has finitely many terms. A Lean proof establishes this
> implication using Chebyshev's bounds and the specialization
> x + 1 = z. This proves **finiteness only**, not that 633555 is
> the final term. [Permanent source link]

Do not add the comment before the exact file compiles in this repository.
