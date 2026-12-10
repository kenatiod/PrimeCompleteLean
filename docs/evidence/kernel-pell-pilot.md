# Kernel Pell pilot: through order 8 and two order-13 chunks

**Date:** 2026-12-10 (UTC). **Result:** PASS.

## Reproducibility

- PrimeCompleteLean commit: `144de8b6c024397098be7d44629556b97b79741b`.
- LC_Solver v7 archive commit: `0999c433fbb2649b2b499dc25279eb69cbe5a2f3`.
- Lean: `leanprover/lean4:v4.33.0-rc1`.
- Mathlib: `6c5a9081e9b704f0d366214e1fd5e68e1538a4b2`.
- GitHub-hosted runner image: ubuntu-26.04.
- [Workflow source at tested commit](https://github.com/kenatiod/PrimeCompleteLean/blob/144de8b6c024397098be7d44629556b97b79741b/.github/workflows/kernel-pell-pilot.yml).
- [CI run 48616476301](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/48616476301) (raw logs/artifacts may require authentication and may expire).

## Verified scope

All 502 full-support Pell parameters in orders 1–8, in 12 chunks,
including all eight coverage checks and combined order-bound theorem.
The existing checker was used with `decide +kernel` instead of
`native_decide`. Sequential chunk compilation was followed by each
order's coverage/assembly build. At order 13, Chunk0001 and the
largest-by-generated-source-size Chunk0128 were tested separately.
Neither these two checks nor the order-8 result establishes complete
order-13 coverage.

The combined theorem is `PrimeComplete.PellCertificate.Compact.Generated.Through08.all_orders`
of type `OrderBound 8 633555`.

## Timings

Extracted from GNU time output in job 149402654502. Wall time includes
command startup, imports, build overhead (where applicable), and checking,
not just kernel reduction. RSS is the reported maximum resident set size,
converted from KiB to GiB; it is not aggregate runner memory.
The per-order build includes coverage and assembly, not an isolated
membership benchmark.

| Command (module prefix abbreviated) | Wall time (m:ss) | Peak RSS (GiB) |
|---|---:|---:|
| `lake build +Through08.Order01.Chunk0001` | 0:07.68 | 6.491 |
| `lake build +Through08.Order01` | 0:07.66 | 6.494 |
| `lake build +Through08.Order02.Chunk0001` | 0:07.56 | 6.491 |
| `lake build +Through08.Order02` | 0:07.67 | 6.496 |
| `lake build +Through08.Order03.Chunk0001` | 0:07.67 | 6.494 |
| `lake build +Through08.Order03` | 0:07.56 | 6.498 |
| `lake build +Through08.Order04.Chunk0001` | 0:07.76 | 6.497 |
| `lake build +Through08.Order04` | 0:07.56 | 6.506 |
| `lake build +Through08.Order05.Chunk0001` | 0:07.97 | 6.501 |
| `lake build +Through08.Order05` | 0:07.96 | 6.535 |
| `lake build +Through08.Order06.Chunk0001` | 0:08.86 | 6.592 |
| `lake build +Through08.Order06` | 0:08.25 | 6.642 |
| `lake build +Through08.Order07.Chunk0001` | 0:10.07 | 6.745 |
| `lake build +Through08.Order07.Chunk0002` | 0:09.77 | 6.706 |
| `lake build +Through08.Order07` | 0:10.46 | 7.037 |
| `lake build +Through08.Order08.Chunk0001` | 0:11.35 | 6.900 |
| `lake build +Through08.Order08.Chunk0002` | 0:11.27 | 6.913 |
| `lake build +Through08.Order08.Chunk0003` | 0:10.77 | 6.844 |
| `lake build +Through08.Order08.Chunk0004` | 0:09.87 | 6.731 |
| `lake build +Through08.Order08` | 0:19.67 | 8.576 |
| `lake build +Through08.All` | 0:07.76 | 6.491 |
| `lake env lean Through13/Order13/Chunk0001.lean` | 0:39.41 | 10.313 |
| `lake env lean Through13/Order13/Chunk0128.lean` | 0:07.79 | 6.832 |

## Strict audit

Verbatim summary lines:

```text
Audited 29/29 declarations; 0 use approved native computation.
Audited 2/2 declarations; 0 use approved native computation.
Audited 2/2 declarations; 0 use approved native computation.
```

The first line concerns the complete Through08 assembly; the others
concern the two order-13 chunks. The combined order-8 theorem and both
order-13 check and bounds theorems report only `propext`,
`Classical.choice`, and `Quot.sound`. No native computation axioms
were permitted in these audits.

## Limitations and next step

This is an unconditional bound, not exact catalogue classification.
The existing exhaustive catalogue uses native computation and is outside
the audited dependency set. Independent-kernel checks remain outstanding.
The complete orders 1–13 run is a separate experiment; do not infer
its outcome from these benchmarks.
