# Mixed exclusion and effective Track 1

Direct exclusion at order r (OrderExcluded r) is sufficient for catalogue
closure. Wall implies direct exclusion, not conversely. The mixed-region
theorem accepts direct exclusion in its finite prefix and uses the
existing effective x1z, lower-bound, Chebyshev and Mathlib tail lemmas
elsewhere.

A tail hypothesis is also introduced, applying to all positive starts
with greatest prime factor above p_R. Its closure theorem requires
separation beyond R; it asserts direct exclusion, not the Wall.
The tail regions theorem discharges the infinite separation premise via
finite lower bounds, finite theta tests and a single Mathlib tail test.
Separation lemmas themselves assume no x1z hypothesis. Tail parameter
screening checks only pairs whose greatest prime factor exceeds p_R.

Parameter screening is mandatory for concrete proposals: the necessary
bound and counterexample lemmas are generic. No specific numerical
counterexample or positive consistency test is yet kernel checked.
## Current provisional Track 1 targets

- Primary (aspirational): `TailEffectiveX1Z 19 (3/2) (67/20) (-27/2)`.
  The reported empirical intercept window is 8.52 natural-log units,
  with approximately 4.5 consistency margin and 3.6 separation margin
  after power-of-two threshold rounding. The hypothesis applies to
  positive starts whose greatest prime factor exceeds 67.
- Operational fallback: `TailEffectiveX1Z 16 (3/2) (71/20) (-201/10)`.
  Its reported window is 3.19, and its minimum rounded separation
  margin is about 1.29. It requires no new Pell certificate generation,
  but orders 14–16 still require kernel verification.
- Block-cover plan: nine primary-path CRT trees covering orders 20–58,
  estimated at about 90 million nodes rather than 254 million per-order
  nodes. See [BLOCK_COVER.md](BLOCK_COVER.md). These are planning estimates,
  not measured Lean performance or certified numerical results.

Order 19 remains an aspirational target pending the worst-branch
feasibility assessment. Do not commission a full order-19 run before
that assessment; order 18 was already expensive to generate.
The order-16 route remains operational while the checker is developed.
Known smooth-pair data are incomplete at higher levels; consistency
screening is empirical, not proof of either effective hypothesis.
Finite grid searches are not proofs of an infinite tail.
Claude's review of 48c70bf motivated the regions extension, and subsequent
joint reviews and experiments motivated the block-cover approach.

Earlier (3/2,1,23) and (2,4,7) were reported refuted by known pairs.
No new finite exclusion, threshold tree or analytic cutoff is asserted.
The literature-assisted premise must be explicit; no new global axiom.
