# Structural mask coverage: kernel production through order 10

2026-12-10 UTC. **PASS**.

- Tested repository commit: `71b19ef93fdc0ab678627ce4cafeb75f2a3a7665`.
- LC_Solver v7 archive commit: `0999c433fbb2649b2b499dc25279eb69cbe5a2f3`.
- Lean `v4.33.0-rc1`; Mathlib `6c5a9081e9b704f0d366214e1fd5e68e1538a4b2`.
- [Structural coverage proof](https://github.com/kenatiod/PrimeCompleteLean/blob/71b19ef93fdc0ab678627ce4cafeb75f2a3a7665/PrimeComplete/MaskCoverage.lean).
- [Importer](https://github.com/kenatiod/PrimeCompleteLean/blob/71b19ef93fdc0ab678627ce4cafeb75f2a3a7665/scripts/import_pell_certificates.py).
- [Run 48630741600](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/48630741600), job 149453690373.

All 2,036 rows in 36 chunks, all ten per-order bounds, and the combined
`PrimeComplete.PellCertificate.Compact.Generated.Through10.all_orders`
of type `OrderBound 10 633555` compiled. Every mask in [1, 2^r)
is covered using local equality checks and adjacent interval composition.
The generic subset-to-mask induction is proved once.

## Performance comparison

| Order assembly | Previous wall time | Structural wall time | Previous RSS GiB | Structural RSS GiB |
|---|---:|---:|---:|---:|
| 8 | 17.82 s | 5.91 s | 8.57 | 6.49 |
| 9 | 112.06 s | 6.01 s | 13.96 | 6.49 |
| 10 | interrupted | 6.02 s | unavailable | 6.49 |

The previous run is documented in [attempt 1](kernel-pell-production-attempt1.md).
These are command-level measurements including startup and imports, not
isolated kernel reduction timings. RSS is not total system memory.

## Completed command timings

| Target (Through10 prefix omitted) | Wall time | Peak RSS GiB |
|---|---:|---:|
| `Order01.Chunk0001` | 0:06.13 | 6.494 |
| `Order01` | 0:06.01 | 6.489 |
| `Order02.Chunk0001` | 0:06.13 | 6.497 |
| `Order02` | 0:06.03 | 6.489 |
| `Order03.Chunk0001` | 0:06.12 | 6.497 |
| `Order03` | 0:06.12 | 6.489 |
| `Order04.Chunk0001` | 0:06.21 | 6.504 |
| `Order04` | 0:06.01 | 6.489 |
| `Order05.Chunk0001` | 0:06.31 | 6.512 |
| `Order05` | 0:06.01 | 6.489 |
| `Order06.Chunk0001` | 0:07.22 | 6.601 |
| `Order06` | 0:06.01 | 6.490 |
| `Order07.Chunk0001` | 0:08.33 | 6.754 |
| `Order07.Chunk0002` | 0:07.82 | 6.714 |
| `Order07` | 0:05.92 | 6.484 |
| `Order08.Chunk0001` | 0:09.52 | 6.907 |
| `Order08.Chunk0002` | 0:09.52 | 6.920 |
| `Order08.Chunk0003` | 0:09.11 | 6.855 |
| `Order08.Chunk0004` | 0:08.10 | 6.742 |
| `Order08` | 0:05.91 | 6.492 |
| `Order09.Chunk0001` | 0:11.21 | 7.159 |
| `Order09.Chunk0002` | 0:11.63 | 7.204 |
| `Order09.Chunk0003` | 0:11.00 | 7.093 |
| `Order09.Chunk0004` | 0:09.71 | 6.941 |
| `Order09.Chunk0005` | 0:11.13 | 7.188 |
| `Order09.Chunk0006` | 0:09.72 | 6.862 |
| `Order09.Chunk0007` | 0:09.01 | 6.855 |
| `Order09.Chunk0008` | 0:08.43 | 6.754 |
| `Order09` | 0:06.01 | 6.488 |
| `Order10.Chunk0001` | 0:14.33 | 7.537 |
| `Order10.Chunk0002` | 0:15.83 | 7.698 |
| `Order10.Chunk0003` | 0:14.43 | 7.512 |
| `Order10.Chunk0004` | 0:12.84 | 7.308 |
| `Order10.Chunk0005` | 0:14.66 | 7.557 |
| `Order10.Chunk0006` | 0:11.04 | 7.092 |
| `Order10.Chunk0007` | 0:11.33 | 7.161 |
| `Order10.Chunk0008` | 0:10.23 | 6.986 |
| `Order10.Chunk0009` | 0:14.14 | 7.500 |
| `Order10.Chunk0010` | 0:13.34 | 7.395 |
| `Order10.Chunk0011` | 0:10.92 | 7.079 |
| `Order10.Chunk0012` | 0:11.23 | 7.112 |
| `Order10.Chunk0013` | 0:14.02 | 7.449 |
| `Order10.Chunk0014` | 0:10.93 | 7.068 |
| `Order10.Chunk0015` | 0:10.33 | 6.977 |
| `Order10.Chunk0016` | 0:09.33 | 6.855 |
| `Order10` | 0:06.02 | 6.492 |
| `All` | 0:06.13 | 6.509 |

## Strict audit

Verbatim summary:

```text
Audited 129/129 declarations; 0 use approved native computation.
PrimeComplete.PellCertificate.Compact.Generated.Through10.Order10.coverage: propext, Classical.choice, Quot.sound
PrimeComplete.PellCertificate.Compact.Generated.Through10.all_orders: propext, Classical.choice, Quot.sound
```

All workflow steps, including artifact upload, succeeded. The general
library build also succeeded; its separate audit permits 19 preexisting
native dependencies outside this strict production theorem.

## Limits and next step

This proves a bound through order 10, not exact classification. Orders
11–13 have not yet been verified with structural coverage. For direct
classification, replace the magnitude-only test by a root-to-known-start
test, including removal or separately proved justification of the
magnitude-only fast path. A separate proof must establish membership
and order of all 28 known starts. The existing native catalogue is not
a dependency of this bound.
