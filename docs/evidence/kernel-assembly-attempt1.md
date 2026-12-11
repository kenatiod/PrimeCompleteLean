# Integrated kernel classification: first attempt

Tested revision `72eb07eff9e2f1681b8c41eb2e3d33d8855f3686`, [run 48665455379](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/48665455379), job 149577255855, 2026-12-10 PST.

**Overall FAIL**: both certificate families reproduced and passed strict
audits, but the headline file failed on two cardinality conversions.

| Stage | Result | Elapsed |
|---|---|---:|
| Independent sieve and audit | PASS | 16m09s |
| Pell bounds through order 13 and audit | PASS | 89m41s |
| Headline module | FAIL | 8s |
| Evidence artifact upload | PASS | 2s |

The general library and Track 1 CI succeeded at the same revision.
The audit log includes (timestamps removed):

```text
PrimeComplete.Track0.KernelSieve.Generated.bounded_catalogue: propext, Classical.choice, Quot.sound
Audited 137/137 declarations; 0 use approved native computation.
PrimeComplete.PellCertificate.Compact.Generated.Through13.A141399_no_term_above_of_wall: propext, Classical.choice, Quot.sound
PrimeComplete.PellCertificate.Compact.Generated.Through13.smallOrderCertificate_proved: propext, Classical.choice, Quot.sound
PrimeComplete.PellCertificate.Compact.Generated.Through13.terminalPairBound_of_wall_certified: propext, Classical.choice, Quot.sound
Audited 810/810 declarations; 0 use approved native computation.
```

The headline compilation reported exactly two type mismatches, in the
unconditional and Wall-conditional cardinality corollaries.
Relevant log excerpts:

```text
error: PrimeComplete/OEIS/A141399Kernel.lean:28:2: Type mismatch: After simplification, term
knownStarts.toFinset.card = 28
{a | a ∈ knownStarts}.ncard = 28
error: PrimeComplete/OEIS/A141399Kernel.lean:50:2: Type mismatch: After simplification, term
knownStarts.toFinset.card = 28
{a | a ∈ knownStarts}.ncard = 28
```

The `simpa` proof simplified away the finset coercion before the
cardinality conversion could apply. The repair at `dc3a3de29b826b01f998be9872cbaa4d4fe48b23` uses
`Set.ncard_coe_finset` explicitly in a reusable helper
`PrimeComplete.OEIS.knownStarts_ncard`, verified against the pinned
Mathlib source. This helper is now included in both strict audit policies
and compiled in the general assembly preflight before the expensive replay.
The headline audit therefore expects 14 declarations rather than 13.
No certificate algorithms or numerical bounds were changed.

The headline theorem file and final strict audit remain unverified until
the corrected integrated workflow succeeds. The launcher proof pin and
audit count must be updated before release.
