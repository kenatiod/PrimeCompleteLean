# External Sylvester–Schur formalization

**Verified and merged into main in project PR #5 (`065cbab`).** Combined hardened CI at `06d4317` passed [root #47567968025](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47567968025) and [xyz #47567967904](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47567967904). All four principal theorems passed the standard-only policy.

[Compatibility build #47564867998](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47564867998) at `b427ec2` passed all 8,722 Lake jobs. The external theorem and all three local bridge theorems report only `propext`, `Classical.choice`, `Quot.sound`. They are now included in the centralized audit policy with no native-computation exceptions.

We reproduce the 18 source files submitted by Adam Kiezun (copyright Meta
Platforms, Inc., Apache-2.0) in [Mathlib PR #39251](https://github.com/leanprover-community/mathlib4/pull/39251).
The exact source commit is [ecae7ee66e59e265cae960d7f06668c1207893b2](https://github.com/akiezun/mathlib4/tree/ecae7ee66e59e265cae960d7f06668c1207893b2/Mathlib/NumberTheory/SylvesterSchur).
The submission was closed without merging on May 12, 2026. Its author
disclosed AI assistance. The closure concerned community contribution
standards and reviewer workload, not a reported mathematical counterexample.
This is a local research integration, not a claim of upstream acceptance.

The proof follows Erdős, *A theorem of Sylvester and Schur* (1934).
Original copyright, author and license notices are retained. The only
initial source modification is relocation of internal module references
from Mathlib.NumberTheory.SylvesterSchur to PrimeComplete.External.SylvesterSchur.
We do not modify or republish Mathlib's top-level import list.

Our root Lean/Mathlib pins remain unchanged (v4.33.0-rc1,
6c5a9081e9b704f0d366214e1fd5e68e1538a4b2).
Compatibility and transitive axiom audits passed before merging.

The local interface is PrimeComplete/Track0/SylvesterSchur.lean:
- sylvester_schur_proved
- sylvester_schur_binomial_proved
- basic_composite_restrictions_proved

These discharge the classical formalization dependency in Structural.lean
using the verified external proof, not the open long-composite-block exclusion
or terminal-pair conjecture. When Mathlib incorporates an official theorem,
prefer replacing the vendored proof with that import and repeating the audits.
