# Kernel production run 48621831726: interrupted at order 10

Date: 2026-12-10 UTC. Result: **incomplete** (runner terminated).

- Repository commit: `89f88289349b91e165c368f84b1631be3fbc7cfb`.
- LC_Solver archive: `0999c433fbb2649b2b499dc25279eb69cbe5a2f3`.
- Lean: `leanprover/lean4:v4.33.0-rc1`.
- Mathlib: `6c5a9081e9b704f0d366214e1fd5e68e1538a4b2`.
- [Workflow](https://github.com/kenatiod/PrimeCompleteLean/blob/89f88289349b91e165c368f84b1631be3fbc7cfb/.github/workflows/kernel-production.yml).
- [Run](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/48621831726), job 149421905949.

## Observed results

All orders 1–9 compiled including coverage and per-order assembly. All
16 chunks at order 10 compiled. This is 36 chunks and 2,036 rows through
order 10, of which 1,013 rows through order 9 have completed per-order
coverage. Order 10 coverage/assembly was interrupted; orders 11–13 were
not reached. The final combined theorem and strict audit were not run.
The previously successful, separately audited order-8 pilot remains valid.

The final order-10 chunk completed at 19:06:08 UTC. The order-10
assembly started, and the runner terminated at 19:08:36 UTC.

Verbatim errors:
```text
##[error]The runner has received a shutdown signal. This can happen when the runner service is stopped, or a manually started runner is canceled.
##[error]Process completed with exit code 143.
```

This is not a reported Lean elaboration error. The actual cause of the
runner shutdown is unknown. The order-9 assembly's peak RSS of about
13.96 GiB and wall time 112.06 s suggest the coverage computation is a
scaling bottleneck. No order-10 assembly memory measurement survived.
Artifact upload was skipped (zero artifacts); the following values were
recovered directly from the completed job log.

## Completed timed commands

Wall time includes startup, imports and build overhead; maximum resident
set size is reported per command, not aggregate runner memory. Order
assembly includes coverage and proof assembly; not isolated coverage.

| Target (Through13 prefix omitted) | Wall time | Peak RSS (GiB) |
|---|---:|---:|
| `Order01.Chunk0001` | 0:06.51 | 6.484 |
| `Order01` | 0:06.40 | 6.494 |
| `Order02.Chunk0001` | 0:06.40 | 6.489 |
| `Order02` | 0:06.40 | 6.494 |
| `Order03.Chunk0001` | 0:06.51 | 6.495 |
| `Order03` | 0:06.41 | 6.492 |
| `Order04.Chunk0001` | 0:06.49 | 6.502 |
| `Order04` | 0:06.52 | 6.502 |
| `Order05.Chunk0001` | 0:06.71 | 6.511 |
| `Order05` | 0:06.60 | 6.534 |
| `Order06.Chunk0001` | 0:07.41 | 6.592 |
| `Order06` | 0:07.00 | 6.637 |
| `Order07.Chunk0001` | 0:08.40 | 6.746 |
| `Order07.Chunk0002` | 0:08.14 | 6.707 |
| `Order07` | 0:08.99 | 7.023 |
| `Order08.Chunk0001` | 0:09.50 | 6.899 |
| `Order08.Chunk0002` | 0:09.50 | 6.908 |
| `Order08.Chunk0003` | 0:09.10 | 6.839 |
| `Order08.Chunk0004` | 0:08.32 | 6.735 |
| `Order08` | 0:17.82 | 8.572 |
| `Order09.Chunk0001` | 0:11.48 | 7.148 |
| `Order09.Chunk0002` | 0:11.43 | 7.187 |
| `Order09.Chunk0003` | 0:10.79 | 7.082 |
| `Order09.Chunk0004` | 0:09.75 | 6.935 |
| `Order09.Chunk0005` | 0:11.72 | 7.176 |
| `Order09.Chunk0006` | 0:09.62 | 6.884 |
| `Order09.Chunk0007` | 0:09.22 | 6.836 |
| `Order09.Chunk0008` | 0:08.51 | 6.745 |
| `Order09` | 1:52.06 | 13.961 |
| `Order10.Chunk0001` | 0:19.36 | 7.515 |
| `Order10.Chunk0002` | 0:15.52 | 7.681 |
| `Order10.Chunk0003` | 0:14.24 | 7.491 |
| `Order10.Chunk0004` | 0:12.84 | 7.286 |
| `Order10.Chunk0005` | 0:14.43 | 7.541 |
| `Order10.Chunk0006` | 0:11.25 | 7.062 |
| `Order10.Chunk0007` | 0:11.95 | 7.131 |
| `Order10.Chunk0008` | 0:10.56 | 6.965 |
| `Order10.Chunk0009` | 0:13.84 | 7.480 |
| `Order10.Chunk0010` | 0:13.43 | 7.381 |
| `Order10.Chunk0011` | 0:11.35 | 7.042 |
| `Order10.Chunk0012` | 0:11.53 | 7.075 |
| `Order10.Chunk0013` | 0:14.09 | 7.434 |
| `Order10.Chunk0014` | 0:11.15 | 7.035 |
| `Order10.Chunk0015` | 0:10.57 | 6.937 |
| `Order10.Chunk0016` | 0:09.57 | 6.831 |

## Next engineering step

Avoid a single global computational subset check at high orders.
Investigate structurally proved coverage using a partition of the
nonempty odd-support subsets and independently checked chunks, or a
proved efficient sorted membership/coverage checker. Preserve
the original mathematical parameter coverage requirement. Re-audit all
final theorem dependencies with the strict standard-axioms policy.
Do not infer the final result from successful row checks alone.
