# Conditional cutoff-41 closure of A141399

The intended milestone is a kernel-verified closure conditional on an explicit
effective x1z hypothesis for greatest prime factors exceeding 41. The source
is [R13Closure.lean](../PrimeComplete/OEIS/R13Closure.lean). Verification of
this new assembly is pending CI; the four low-order arithmetic certificates
already passed independent replay and the 48-declaration audit at 902ec08.

For all positive natural m with P = P⁺(m(m+1)) > 41, assume

    log m ≤ (67/20) P^(2/3) − 27/2.

Under this single mathematical hypothesis the headline states that A141399
equals the explicit 28-element catalogue. Two corollaries give its cardinality
and greatest element 633555. This is not an unconditional closure. External
exhaustive Pell evidence at greatest primes 43, 47, 53 and 59 supports but
does not formally prove the envelope there; the envelope beyond 59 remains
conjectural.

## Coverage

| Orders | Proof source |
| --- | --- |
| 1–13 | Generated kernel Pell and sieve catalogue |
| 14–17 | R13 witness-list checks and exact thresholds |
| 18–19 | R17 bridge |
| 20–21 | Exact CRT floor 2^65 and endpoint separation |
| 22–23 | Exact CRT floor 2^73 and endpoint separation |
| 24–26 | Exact CRT floor 2^86 and endpoint separation |
| 27–29 | Exact CRT floor 2^91 and endpoint separation |
| 30–34 | Exact CRT floor 2^111 and endpoint separation |
| 35–38 | Exact CRT floor 2^125 and endpoint separation |
| 39–44 | Exact CRT floor 2^142 and endpoint separation |
| 45–50 | Exact CRT floor 2^162 and endpoint separation |
| 51–58 | Exact CRT floor 2^183 and endpoint separation |
| 59–539 | Exact Chebyshev interval checks |
| 540 and higher | Mathlib Chebyshev tail |

R13ClosureCore is in the ordinary build, with four distributed bounds as
explicit inputs. R13Closure imports their actual proofs plus the generated
small-order catalogue: it does not assume those bounds or the Wall. It is
intentionally not imported by the ordinary root, which would rebuild the
large distributed certificates.

## Reproduction

For an independent from-source replay, use the pinned toolchain and Mathlib
specified by lean-toolchain and lake-manifest.json. Install git, elan and
Python 3, clone this repository, check out the commit being verified, and run
`lake exe cache get`. Obtain the LC_Solver archive at the commit specified in
kernel-a141399-assembly.yml. Generate the prefix with the exact pinned
import_pell_certificates.py --max-order 13 --kernel-only and
generate_kernel_sieve.py commands in that workflow. Build A141399Kernel and
the four distributed Block{35,39,45,51}Assembly modules; this from-source
route requires substantial compute and memory. Then build
`lake build +PrimeComplete.OEIS.R13Closure`, replay with
`lake env leanchecker -v PrimeComplete.OEIS.R13Closure`, and audit using
`lake env lean PrimeComplete/OEIS/R13ClosureAudit.lean` and
scripts/r13_closure_policy.json. The existing distributed workflows document
the lower-memory sharded route.

## Milestone CI reuse

The kernel assembly workflow can assemble the new headline using already
independently replayed compiled shards, avoiding expensive leaf regeneration.
The exact successful runs are recorded in scripts/r13_closure_runs.json:
- Block 35: [run 49840865595](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/49840865595), checkout da52ee575146ad85dad6ef31cceb92fa9a2c0fdb.
- Block 39: [run 49840865636](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/49840865636), checkout da52ee575146ad85dad6ef31cceb92fa9a2c0fdb.
- Block 45: [run 49551038747](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/49551038747), checkout 4c3b7406c21943c9ed1da345271db68c5e246648.
- Block 51: [run 49701918145](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/49701918145), checkout 333a42319fc75cb24b5a2a00d67d822315ff285e.

The replay script checks the original run status, historical checkout tree,
merged tree, dependency source equality, toolchain and block-specific audit
configuration, and unchanged workflow job bodies. It uses the original
artifact validation/assembly scripts, substituting only the historical
commit pin. Shared-data hashes, shard and receipt coverage, source and
artifact hashes, and block51 group manifests remain checked. All intermediate
assembly modules and the new headline are checked; strict headline audit
rejects nonstandard axioms. Imported leaf proofs were independently replayed
in the original successful runs, not replayed again in this milestone job.
Artifacts are not permanent and hashes alone do not prove mathematical
correctness. If they expire or dependencies change, obtain fresh successful
distributed runs and update the pinned replay plan after review, or rebuild
from source.

The milestone step is enabled for relevant PR changes or explicit manual
dispatch of the existing kernel assembly workflow with r13_closure=true.
Ordinary main/scheduled runs continue the existing classification checks
without repeating the milestone assembly. No distributed trigger or
verification implementation is changed.

Block 51 uses a paginated REST download of exact artifact IDs because the
cross-run download action returned only the first 200 artifacts in run
49929937602 (71 of 128 producer shards and all 128 replay artifacts).
The coverage guard correctly stopped before block51 assembly. No proof
source or certificate acceptance criterion changed.
