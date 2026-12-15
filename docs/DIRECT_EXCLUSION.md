# Mixed exclusion and effective Track 1

Direct exclusion at order r (OrderExcluded r) is sufficient for catalogue
closure. Wall implies direct exclusion, not conversely. The mixed-region
theorem accepts direct exclusion in its finite prefix and uses the
existing effective x1z, lower-bound, Chebyshev and Mathlib tail lemmas
elsewhere.

A tail hypothesis applies to all positive starts with greatest prime
factor above p_R, not just prime-complete starts. Its closure theorem
requires separation beyond R; it asserts direct exclusion, not the Wall.
The tail regions theorem discharges the infinite separation premise via
finite lower bounds, finite theta tests and a single Mathlib tail test.
Separation lemmas themselves assume no x1z hypothesis. Tail parameter
screening checks only pairs whose greatest prime factor exceeds p_R.

## Production target, December 14–15, 2026

- Primary: `TailEffectiveX1Z 17 (3/2) (67/20) (-27/2)`, covering
  positive starts whose greatest prime factor exceeds 59. This extends
  the previous R=19 domain to include primes 61 and 67; the constants
  are unchanged. Empirical consistency checks are not a proof of the
  effective hypothesis.
- Orders 1–13: existing kernel classification.
- Orders 14–17: unconditional direct exclusions from LC_Solver v7 Pell
  certificates. Archive generation is reported complete through 17;
  large fundamental-unit literals require kernel benchmarks.
- Order 18: ordinary CRT exclusion at threshold 2^57.
- Order 19: bounded prime-complete exclusion at threshold 2^61 using
  an extra-prime witness (8219), not A118478 separation.
- Orders 20–58: nine CRT blocks, eight merged after PR #47.
- Orders 59–539: intended finite Chebyshev theta tests.
- Orders 540 and above: intended Mathlib analytic tail.

The proposed R17Bridge theorem accepts the explicit R=17 hypothesis
and separate unconditional prefix through 17. It supplies exclusions
at 18 and 19 under that hypothesis, weakens the hypothesis to the
internal cutoff 19, and invokes the existing block-cover closure.
Its remaining block, prefix and analytic premises are explicit.
The newly submitted implementation requires successful kernel
compilation, standard-only axiom auditing and independent review.

The previous R=16 alternative, with parameters (3/2,71/20,-201/10),
remains a fallback, not the chosen route. Known smooth-pair data are
incomplete at higher levels. Finite grid searches are not proofs of
an infinite tail. Earlier (3/2,1,23) and (2,4,7) were reported refuted
by known pairs. The literature-assisted premise must be explicit;
no new global axiom.

See [BLOCK_COVER.md](BLOCK_COVER.md) for the CRT plan.
