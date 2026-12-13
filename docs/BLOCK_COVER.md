# A118478 block-cover separation

Claude proposed exploiting monotonicity of A118478 (December 2026).
The least positive CRT-admissible start cannot decrease when another
prime is imposed. A lower bound at s can therefore certify the
whole interval [s,e] if it exceeds the envelope at e.

Each block is a triple (s,e,L), with positivity of L, a certified
lower bound L <= A118478(s), and strict envelope separation at e.
Coverage of every order in (R,S] is a separate finite obligation.
No exact minima or numerical certificates are asserted here.

Primary aspirational route: R=19, kappa=3/2, C=67/20, B=-27/2.
Operational fallback: R=16, kappa=3/2, C=71/20, B=-201/10.
Order-19 Pell generation is not yet commissioned; profile the existing
order-18 archive and benchmark the hardest branches first.

Reported primary blocks: 20–21, 22–23, 24–26, 27–29, 30–34,
35–38, 39–44, 45–50, 51–58. These are planning data only.
The largest block requires a chunked CRT checker; actual kernel
cost remains unmeasured. Retain B=-27/2 rather than strengthening
the hypothesis merely to reduce computation.
