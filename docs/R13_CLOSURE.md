# Conditional cutoff-41 closure of A141399

This milestone is a kernel-verified closure conditional on an explicit
effective x1z hypothesis for greatest prime factors exceeding 41. The source
is [R13Closure.lean](../PrimeComplete/OEIS/R13Closure.lean).
All nine workflows passed for
[cf9d1b3](https://github.com/kenatiod/PrimeCompleteLean/commit/cf9d1b3191575f6a3a87239075821649b052d41f),
including the complete [assembly run 49971859839](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/49971859839)
and the [low-order witness run 49971859847](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/49971859847).
The synthetic checkout 7c8886d6ac33f74203f215bbc1cf4241e0609702 has the
same Git tree as cf9d1b3 (69b8346a59fd8b6ce5250f091f01ab22505f8cd5).
The final three declarations independently replayed with leanchecker
and passed the strict transitive axiom audit: only propext,
Classical.choice and Quot.sound. No native-computation axioms or sorryAx
were accepted. See the [detailed evidence record](evidence/r13-closure-2026-12-17.md).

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

Use the fixed [R13 release and evidence](https://github.com/kenatiod/PrimeCompleteLean/releases/tag/A141399-R13-closure-v1)
and the [cross-platform R13 reproduction guide](../reproduce/r13/README.md),
which includes Git, Python, elan/Lake installation instructions and
separate source-build and archived-certificate routes. The older
Wall-based launchers retain their original proof pin. The source route
rebuilds/replays every relevant CRT leaf; the archived route mirrors
the successful R13 assembly and uses already independently replayed
shards. The new full driver has not yet been independently executed to
completion on all three operating systems.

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
Actions artifacts are not permanent. The release process preserves the 366
original ZIPs from all four distributed block runs and the two final R13
audit runs, with their exact [pinned manifest](../reproduce/r13/archive_manifest.json)
and bundle checksum. The archive workflow verifies every original byte
digest and exact coverage, including a read-back of the release asset
before publication. Use the [release page](https://github.com/kenatiod/PrimeCompleteLean/releases/tag/A141399-R13-closure-v1)
for the published bundle and the reproduction guide for reassembly from
those files. Hashes alone do not prove mathematical correctness. If the
historical run metadata disappears or dependencies change, use from-source
verification or obtain newly checked distributed runs.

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

## Independent review and attribution

Ken Clements and ChatGPT (OpenAI, GPT-6) developed the mathematical and
Lean proof collaboratively, with constructive assistance and independent
review from Claude Opus 5.5 (Anthropic). Claude approved PR #53 at cf9d1b3:
he checked the single explicit hypothesis, all order-coverage interfaces,
the actual supplied distributed bounds, both corollaries and the strict
axiom policy, and independently compared the pinned historical tree and
complete local proof-source dependency closure (plus the toolchain and
manifest) of each distributed block against the final proof. All matched.
The archived artifact reuse and the outstanding mathematical hypothesis
are explicit limitations, not additional undisclosed mathematical premises.
