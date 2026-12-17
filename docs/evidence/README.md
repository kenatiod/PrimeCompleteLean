# Verification evidence

Keep public, version-controlled summaries of significant successful and
failed verification runs here. CI artifacts are supplementary and can
expire or require authentication; a reviewer should be able to assess
the result from the Markdown alone.

For each significant run record the tested repository commit, data archive
commit, Lean and Mathlib versions, workflow/run link, verified theorem
scope, parameter and chunk counts, per-chunk and per-order timings and
peak memory where measured, transitive axiom audit, and limitations.
For failures include the actual relevant error text and distinguish
partial progress from completed verification. Use commit-pinned public
source links when sharing results with reviewers, and do not publish
credentials or private log content.

## Evidence index

- [Kernel Pell pilot through order 8 and order-13 benchmarks](kernel-pell-pilot.md)
- [Production run interrupted at order 10](kernel-pell-production-attempt1.md)
- [Structural coverage succeeds through order 10](kernel-pell-structural-through10.md)
- [Full structural kernel-only certification through order 13](kernel-pell-structural-through13.md)
- [Independent kernel sieve pilot](kernel-sieve-pilot.md)
- [Successful 10,000-start kernel sieve benchmark](kernel-sieve-pilot-10k.md)
- [Complete independent kernel sieve catalogue](kernel-sieve-full-catalogue.md)
- [First integrated kernel assembly attempt: both certificate audits passed; cardinality bridge failed](kernel-assembly-attempt1.md)

- [Successful R13 cutoff-41 conditional closure (December 17, 2026)](r13-closure-2026-12-17.md)
