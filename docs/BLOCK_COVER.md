# A118478 block-cover separation

Claude proposed exploiting monotonicity of A118478 (December 2026).
The least positive CRT-admissible start cannot decrease when another
prime is imposed. A lower bound at s can therefore certify the
whole interval [s,e] if it exceeds the envelope at e.

Each block is a triple (s,e,L), with positivity of L, a certified
lower bound L <= A118478(s), and strict envelope separation at e.
Coverage of every order in (R,S] is a separate finite obligation.

## Production route (R=17)

Primary hypothesis: `TailEffectiveX1Z 17 (3/2) (67/20) (-27/2)`.
Only the cutoff is changed from the previous R=19 route. Orders
14–17 require unconditional Pell exclusion, and generation through
17 is reported complete; kernel feasibility remains to be established.

Order 18: the proposed bound is 2^57 < A118478(18).
Order 19: the allocation floor lies below the effective ceiling, so
a plain lower-bound block cannot suffice. Among allocations up to
2^61 there is one surviving start, 261062105979210899; its successor
is divisible by the extra prime 8219. The new witness checker proves
bounded exclusion of prime-complete starts, rather than an A118478 bound.
Both computations are represented in ThresholdWitness.lean; their
Lean verification and independent review are required before promotion.

The R17Bridge module extends the conditional prefix through order 19,
then restricts the R=17 hypothesis to R=19 and reuses the existing
block-region closure. This avoids changing the certified block architecture.

Primary blocks: 20–21, 22–23, 24–26, 27–29, 30–34,
35–38, 39–44, 45–50, 51–58. The first eight have passed production
verification and are merged as of PR #47. The last remains outstanding.
Its shard sizing must be based on measured resource costs.
Retain B=-27/2 rather than strengthening the hypothesis merely to
reduce computation.

The former R=16 alternative remains a separate fallback, not the
selected production hypothesis. No finite numerical certificate,
analytic cutoff or final conditional catalogue theorem should be
described as verified before its applicable kernel audits pass.
