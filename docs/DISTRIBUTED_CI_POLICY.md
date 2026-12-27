# Distributed certificate CI policy

Agreed 2026-12-16 by Ken Clements, Claude and ChatGPT following PR #51.
The production certificates are immutable proof artifacts unless a dependency
changes; adding a separate headline theorem does not justify regeneration.

| Scope | Covered orders | Scheduled replay (UTC) |
| --- | --- | --- |
| block35 | 35–38 | 1st of each month, 08:37 |
| block39 | 39–44 | 8th of each month, 09:37 |
| block45 | 45–50 | 15th of each month, 10:37 |
| block51 | 51–58 | 22nd of each month, 12:37 |

Manual workflow dispatch remains available. Both main pushes and PRs
automatically trigger the relevant distributed certificate workflow when
a proof dependency, certificate source, Lean/Mathlib pin, generation or
verification script, per-block audit policy, or workflow definition changes.
The Threshold dependency paths are explicit rather than a wildcard:
ThresholdTree, ThresholdCut, ThresholdIndexed, ThresholdUniform.
The existing source-only dependency lint checks import coverage on every PR
and main push. New dependencies must be added to the trigger lists.

The shared production-headline registry is not a trigger by itself; the
ordinary root and classification audit scopes remain subject to their
respective CI. The per-block theorem names must continue to match the
registered assembly headlines, and each is checked against its strict
per-block axiom policy. Audit checker code and per-block policies remain
triggers. Changes to a block's registry scope are substantive: update
its corresponding policy/source as appropriate, or explicitly dispatch
that block's verification. Documentation changes do not regenerate blocks.

Migration exception: the single schedule/path-filter-only administration
commit following the PR #51 merge uses GitHub's skip-ci directive to avoid
launching all four distributed workflows solely because their schedules and
path filters changed. No proof source, numerical data, checker code or
axiom policy changes in this commit. The next ordinary PR runs the
dependency lint normally. This is not a standing exception for changes
to verification code, toolchain, mathematical sources or audit policies.

PR #51 cancellation exception and evidence:
https://github.com/kenatiod/PrimeCompleteLean/pull/51#issuecomment-7782440678
