# Full structural kernel-only Pell certification through order 13

2026-12-10 UTC. **PASS**.

## Reproducibility

- Tested repository commit: `c9f622e7aea6d99f406cca5466ca21be5697d256`.
- LC_Solver v7 archive commit: `0999c433fbb2649b2b499dc25279eb69cbe5a2f3`.
- Lean `v4.33.0-rc1`; Mathlib `6c5a9081e9b704f0d366214e1fd5e68e1538a4b2`.
- Standard GitHub-hosted ubuntu-latest runner.
- [Workflow](https://github.com/kenatiod/PrimeCompleteLean/blob/c9f622e7aea6d99f406cca5466ca21be5697d256/.github/workflows/kernel-production.yml).
- [Structural coverage proof](https://github.com/kenatiod/PrimeCompleteLean/blob/c9f622e7aea6d99f406cca5466ca21be5697d256/PrimeComplete/MaskCoverage.lean).
- [Importer](https://github.com/kenatiod/PrimeCompleteLean/blob/c9f622e7aea6d99f406cca5466ca21be5697d256/scripts/import_pell_certificates.py).
- [Run 48638779871](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/48638779871), job 149482301592.
- Run started 20:20:28 UTC, final status updated 21:42:27 UTC (81 min 59 s).
- Sequential verification step ran 20:23:59–21:42:17 UTC (78 min 18 s).
- All workflow steps, including evidence artifact upload, succeeded.

## Certified result

All 16,369 full-support Pell parameter rows in 260 chunks, all thirteen
per-order bounds, and the combined theorem compiled. Coverage is proved
via consecutive mask ranges using the generic subset-to-mask induction,
rather than a global computational subset test.

The generated headline declarations in namespace
`PrimeComplete.PellCertificate.Compact.Generated.Through13` are:

```lean
all_orders : OrderBound 13 633555
smallOrderCertificate_proved : SmallOrderCertificate
```

That is, for every positive order r ≤ 13 and every prime-complete
consecutive product m*(m+1) of order r, m ≤ 633555.

## Strict axiom audit

Verbatim summary lines from the job log:

```text
PrimeComplete.PellCertificate.Compact.Generated.Through13.all_orders: propext, Classical.choice, Quot.sound
PrimeComplete.PellCertificate.Compact.Generated.Through13.smallOrderCertificate_proved: propext, Classical.choice, Quot.sound
Audited 808/808 declarations; 0 use approved native computation.
```

## Performance

Command-level wall time includes startup, imports and build overhead.
Peak RSS is maximum resident set size reported by GNU time, not total
system memory. Chunk time is the sum of separate sequential commands.
All values below are from the completed run logs.

| Order | Rows | Chunks | Total chunk time (s) | Max chunk RSS (GiB) | Assembly (s) | Assembly RSS (GiB) |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 5.95 | 6.854 | 5.85 | 6.851 |
| 2 | 3 | 1 | 5.94 | 6.860 | 5.94 | 6.851 |
| 3 | 7 | 1 | 6.05 | 6.862 | 6.05 | 6.851 |
| 4 | 15 | 1 | 6.06 | 6.866 | 5.95 | 6.851 |
| 5 | 31 | 1 | 6.34 | 6.870 | 6.04 | 6.852 |
| 6 | 63 | 1 | 7.04 | 6.967 | 5.84 | 6.852 |
| 7 | 127 | 2 | 16.07 | 7.113 | 5.97 | 6.847 |
| 8 | 255 | 4 | 37.06 | 7.280 | 6.17 | 6.854 |
| 9 | 511 | 8 | 85.62 | 7.560 | 6.26 | 6.850 |
| 10 | 1023 | 16 | 199.44 | 8.071 | 6.15 | 6.852 |
| 11 | 2047 | 32 | 456.30 | 8.588 | 5.93 | 6.861 |
| 12 | 4095 | 64 | 1105.02 | 10.077 | 5.85 | 6.895 |
| 13 | 8191 | 128 | 2673.78 | 11.339 | 6.36 | 6.924 |

Combined assembly: 6.36 s, 6.990 GiB.
Peak measured RSS across commands: 11.339 GiB (`lake build +PrimeComplete.Certificates.Generated.Through13.Order13.Chunk0009`).
Slowest command: 0:40.99 (`lake build +PrimeComplete.Certificates.Generated.Through13.Order13.Chunk0009`).

Order-13 coverage/assembly completed in 6.36 s, versus 112.06 s for
order 9 with the old global coverage method. The previous order-10
interruption and successful structural order-10 benchmark are
documented separately in this directory. These are different-run
measurements, not controlled microbenchmarks.

## All 274 command measurements

| Target (Through13 prefix omitted) | Wall time | Peak RSS (GiB) |
|---|---:|---:|
| `Order01.Chunk0001` | 0:05.95 | 6.854 |
| `Order01` | 0:05.85 | 6.851 |
| `Order02.Chunk0001` | 0:05.94 | 6.860 |
| `Order02` | 0:05.94 | 6.851 |
| `Order03.Chunk0001` | 0:06.05 | 6.862 |
| `Order03` | 0:06.05 | 6.851 |
| `Order04.Chunk0001` | 0:06.06 | 6.866 |
| `Order04` | 0:05.95 | 6.851 |
| `Order05.Chunk0001` | 0:06.34 | 6.870 |
| `Order05` | 0:06.04 | 6.852 |
| `Order06.Chunk0001` | 0:07.04 | 6.967 |
| `Order06` | 0:05.84 | 6.852 |
| `Order07.Chunk0001` | 0:08.23 | 7.113 |
| `Order07.Chunk0002` | 0:07.84 | 7.076 |
| `Order07` | 0:05.97 | 6.847 |
| `Order08.Chunk0001` | 0:09.56 | 7.267 |
| `Order08.Chunk0002` | 0:09.76 | 7.280 |
| `Order08.Chunk0003` | 0:09.37 | 7.216 |
| `Order08.Chunk0004` | 0:08.37 | 7.100 |
| `Order08` | 0:06.17 | 6.854 |
| `Order09.Chunk0001` | 0:11.78 | 7.525 |
| `Order09.Chunk0002` | 0:12.18 | 7.560 |
| `Order09.Chunk0003` | 0:11.37 | 7.455 |
| `Order09.Chunk0004` | 0:10.18 | 7.311 |
| `Order09.Chunk0005` | 0:11.98 | 7.547 |
| `Order09.Chunk0006` | 0:09.98 | 7.253 |
| `Order09.Chunk0007` | 0:09.47 | 7.211 |
| `Order09.Chunk0008` | 0:08.68 | 7.114 |
| `Order09` | 0:06.26 | 6.850 |
| `Order10.Chunk0001` | 0:14.77 | 7.911 |
| `Order10.Chunk0002` | 0:15.48 | 8.071 |
| `Order10.Chunk0003` | 0:14.26 | 7.883 |
| `Order10.Chunk0004` | 0:12.88 | 7.673 |
| `Order10.Chunk0005` | 0:14.38 | 7.937 |
| `Order10.Chunk0006` | 0:11.06 | 7.452 |
| `Order10.Chunk0007` | 0:11.56 | 7.515 |
| `Order10.Chunk0008` | 0:10.27 | 7.349 |
| `Order10.Chunk0009` | 0:14.06 | 7.875 |
| `Order10.Chunk0010` | 0:13.56 | 7.773 |
| `Order10.Chunk0011` | 0:10.98 | 7.436 |
| `Order10.Chunk0012` | 0:11.16 | 7.478 |
| `Order10.Chunk0013` | 0:14.18 | 7.829 |
| `Order10.Chunk0014` | 0:10.96 | 7.427 |
| `Order10.Chunk0015` | 0:10.50 | 7.338 |
| `Order10.Chunk0016` | 0:09.38 | 7.223 |
| `Order10` | 0:06.15 | 6.852 |
| `Order11.Chunk0001` | 0:18.28 | 8.337 |
| `Order11.Chunk0002` | 0:19.79 | 8.588 |
| `Order11.Chunk0003` | 0:18.36 | 8.437 |
| `Order11.Chunk0004` | 0:15.66 | 8.116 |
| `Order11.Chunk0005` | 0:17.67 | 8.375 |
| `Order11.Chunk0006` | 0:13.97 | 7.806 |
| `Order11.Chunk0007` | 0:14.29 | 7.877 |
| `Order11.Chunk0008` | 0:12.89 | 7.645 |
| `Order11.Chunk0009` | 0:17.86 | 8.365 |
| `Order11.Chunk0010` | 0:16.78 | 8.223 |
| `Order11.Chunk0011` | 0:14.27 | 7.870 |
| `Order11.Chunk0012` | 0:14.97 | 7.996 |
| `Order11.Chunk0013` | 0:16.57 | 8.222 |
| `Order11.Chunk0014` | 0:13.87 | 7.807 |
| `Order11.Chunk0015` | 0:13.58 | 7.705 |
| `Order11.Chunk0016` | 0:11.48 | 7.468 |
| `Order11.Chunk0017` | 0:19.69 | 8.571 |
| `Order11.Chunk0018` | 0:14.99 | 7.954 |
| `Order11.Chunk0019` | 0:16.08 | 8.089 |
| `Order11.Chunk0020` | 0:13.78 | 7.768 |
| `Order11.Chunk0021` | 0:14.78 | 7.891 |
| `Order11.Chunk0022` | 0:12.55 | 7.658 |
| `Order11.Chunk0023` | 0:12.94 | 7.722 |
| `Order11.Chunk0024` | 0:10.95 | 7.480 |
| `Order11.Chunk0025` | 0:13.85 | 7.852 |
| `Order11.Chunk0026` | 0:11.65 | 7.551 |
| `Order11.Chunk0027` | 0:13.55 | 7.811 |
| `Order11.Chunk0028` | 0:11.66 | 7.581 |
| `Order11.Chunk0029` | 0:10.74 | 7.472 |
| `Order11.Chunk0030` | 0:09.83 | 7.350 |
| `Order11.Chunk0031` | 0:10.04 | 7.350 |
| `Order11.Chunk0032` | 0:08.93 | 7.253 |
| `Order11` | 0:05.93 | 6.861 |
| `Order12.Chunk0001` | 0:29.25 | 9.786 |
| `Order12.Chunk0002` | 0:31.56 | 10.077 |
| `Order12.Chunk0003` | 0:26.86 | 9.631 |
| `Order12.Chunk0004` | 0:22.05 | 9.087 |
| `Order12.Chunk0005` | 0:26.35 | 9.662 |
| `Order12.Chunk0006` | 0:18.75 | 8.539 |
| `Order12.Chunk0007` | 0:20.16 | 8.749 |
| `Order12.Chunk0008` | 0:17.05 | 8.302 |
| `Order12.Chunk0009` | 0:26.66 | 9.656 |
| `Order12.Chunk0010` | 0:23.85 | 9.184 |
| `Order12.Chunk0011` | 0:19.27 | 8.592 |
| `Order12.Chunk0012` | 0:21.08 | 8.718 |
| `Order12.Chunk0013` | 0:24.35 | 9.356 |
| `Order12.Chunk0014` | 0:18.56 | 8.512 |
| `Order12.Chunk0015` | 0:16.14 | 8.245 |
| `Order12.Chunk0016` | 0:14.65 | 7.952 |
| `Order12.Chunk0017` | 0:28.67 | 9.877 |
| `Order12.Chunk0018` | 0:21.48 | 8.958 |
| `Order12.Chunk0019` | 0:21.85 | 9.066 |
| `Order12.Chunk0020` | 0:19.05 | 8.610 |
| `Order12.Chunk0021` | 0:19.05 | 8.604 |
| `Order12.Chunk0022` | 0:15.95 | 8.191 |
| `Order12.Chunk0023` | 0:16.86 | 8.282 |
| `Order12.Chunk0024` | 0:15.18 | 8.034 |
| `Order12.Chunk0025` | 0:20.56 | 8.765 |
| `Order12.Chunk0026` | 0:15.65 | 8.070 |
| `Order12.Chunk0027` | 0:18.96 | 8.492 |
| `Order12.Chunk0028` | 0:16.76 | 8.299 |
| `Order12.Chunk0029` | 0:13.23 | 7.852 |
| `Order12.Chunk0030` | 0:12.44 | 7.691 |
| `Order12.Chunk0031` | 0:13.05 | 7.772 |
| `Order12.Chunk0032` | 0:12.45 | 7.674 |
| `Order12.Chunk0033` | 0:21.57 | 8.934 |
| `Order12.Chunk0034` | 0:19.18 | 8.575 |
| `Order12.Chunk0035` | 0:21.27 | 8.939 |
| `Order12.Chunk0036` | 0:20.55 | 8.885 |
| `Order12.Chunk0037` | 0:16.76 | 8.289 |
| `Order12.Chunk0038` | 0:14.24 | 7.977 |
| `Order12.Chunk0039` | 0:14.05 | 7.935 |
| `Order12.Chunk0040` | 0:14.04 | 7.935 |
| `Order12.Chunk0041` | 0:24.07 | 9.205 |
| `Order12.Chunk0042` | 0:15.05 | 8.064 |
| `Order12.Chunk0043` | 0:14.95 | 8.091 |
| `Order12.Chunk0044` | 0:13.44 | 7.886 |
| `Order12.Chunk0045` | 0:13.25 | 7.771 |
| `Order12.Chunk0046` | 0:11.88 | 7.610 |
| `Order12.Chunk0047` | 0:12.53 | 7.695 |
| `Order12.Chunk0048` | 0:10.76 | 7.459 |
| `Order12.Chunk0049` | 0:18.85 | 8.554 |
| `Order12.Chunk0050` | 0:17.55 | 8.367 |
| `Order12.Chunk0051` | 0:15.34 | 8.099 |
| `Order12.Chunk0052` | 0:13.65 | 7.883 |
| `Order12.Chunk0053` | 0:13.65 | 7.829 |
| `Order12.Chunk0054` | 0:11.75 | 7.584 |
| `Order12.Chunk0055` | 0:12.76 | 7.744 |
| `Order12.Chunk0056` | 0:11.04 | 7.548 |
| `Order12.Chunk0057` | 0:14.54 | 8.053 |
| `Order12.Chunk0058` | 0:13.54 | 7.893 |
| `Order12.Chunk0059` | 0:12.75 | 7.751 |
| `Order12.Chunk0060` | 0:10.04 | 7.373 |
| `Order12.Chunk0061` | 0:13.16 | 7.784 |
| `Order12.Chunk0062` | 0:10.94 | 7.498 |
| `Order12.Chunk0063` | 0:11.05 | 7.523 |
| `Order12.Chunk0064` | 0:09.04 | 7.230 |
| `Order12` | 0:05.85 | 6.895 |
| `Order13.Chunk0001` | 0:34.68 | 10.683 |
| `Order13.Chunk0002` | 0:34.48 | 10.616 |
| `Order13.Chunk0003` | 0:36.08 | 10.804 |
| `Order13.Chunk0004` | 0:27.66 | 9.842 |
| `Order13.Chunk0005` | 0:32.36 | 10.453 |
| `Order13.Chunk0006` | 0:24.36 | 9.169 |
| `Order13.Chunk0007` | 0:24.19 | 9.304 |
| `Order13.Chunk0008` | 0:20.97 | 8.815 |
| `Order13.Chunk0009` | 0:40.99 | 11.339 |
| `Order13.Chunk0010` | 0:31.17 | 10.242 |
| `Order13.Chunk0011` | 0:29.36 | 9.725 |
| `Order13.Chunk0012` | 0:27.67 | 9.695 |
| `Order13.Chunk0013` | 0:30.87 | 10.180 |
| `Order13.Chunk0014` | 0:31.78 | 9.695 |
| `Order13.Chunk0015` | 0:22.61 | 8.924 |
| `Order13.Chunk0016` | 0:19.89 | 8.539 |
| `Order13.Chunk0017` | 0:35.36 | 10.890 |
| `Order13.Chunk0018` | 0:31.65 | 10.272 |
| `Order13.Chunk0019` | 0:29.65 | 10.124 |
| `Order13.Chunk0020` | 0:26.55 | 9.760 |
| `Order13.Chunk0021` | 0:23.14 | 9.237 |
| `Order13.Chunk0022` | 0:20.46 | 8.713 |
| `Order13.Chunk0023` | 0:21.97 | 8.956 |
| `Order13.Chunk0024` | 0:20.89 | 8.813 |
| `Order13.Chunk0025` | 0:27.08 | 9.606 |
| `Order13.Chunk0026` | 0:21.69 | 8.861 |
| `Order13.Chunk0027` | 0:25.48 | 9.383 |
| `Order13.Chunk0028` | 0:23.67 | 9.254 |
| `Order13.Chunk0029` | 0:19.28 | 8.510 |
| `Order13.Chunk0030` | 0:17.58 | 8.302 |
| `Order13.Chunk0031` | 0:19.39 | 8.498 |
| `Order13.Chunk0032` | 0:17.00 | 8.209 |
| `Order13.Chunk0033` | 0:26.79 | 9.546 |
| `Order13.Chunk0034` | 0:23.70 | 9.154 |
| `Order13.Chunk0035` | 0:25.89 | 9.460 |
| `Order13.Chunk0036` | 0:25.69 | 9.469 |
| `Order13.Chunk0037` | 0:20.77 | 8.730 |
| `Order13.Chunk0038` | 0:17.78 | 8.318 |
| `Order13.Chunk0039` | 0:17.27 | 8.285 |
| `Order13.Chunk0040` | 0:18.77 | 8.499 |
| `Order13.Chunk0041` | 0:33.97 | 10.676 |
| `Order13.Chunk0042` | 0:19.47 | 8.580 |
| `Order13.Chunk0043` | 0:20.25 | 8.741 |
| `Order13.Chunk0044` | 0:18.84 | 8.592 |
| `Order13.Chunk0045` | 0:16.65 | 8.320 |
| `Order13.Chunk0046` | 0:14.24 | 7.930 |
| `Order13.Chunk0047` | 0:15.55 | 8.136 |
| `Order13.Chunk0048` | 0:14.04 | 7.898 |
| `Order13.Chunk0049` | 0:23.67 | 9.286 |
| `Order13.Chunk0050` | 0:21.26 | 8.912 |
| `Order13.Chunk0051` | 0:19.76 | 8.596 |
| `Order13.Chunk0052` | 0:16.96 | 8.304 |
| `Order13.Chunk0053` | 0:16.27 | 8.157 |
| `Order13.Chunk0054` | 0:14.27 | 7.889 |
| `Order13.Chunk0055` | 0:15.37 | 8.095 |
| `Order13.Chunk0056` | 0:15.33 | 8.026 |
| `Order13.Chunk0057` | 0:19.47 | 8.585 |
| `Order13.Chunk0058` | 0:20.05 | 8.760 |
| `Order13.Chunk0059` | 0:18.46 | 8.503 |
| `Order13.Chunk0060` | 0:13.36 | 7.704 |
| `Order13.Chunk0061` | 0:18.07 | 8.378 |
| `Order13.Chunk0062` | 0:14.68 | 7.935 |
| `Order13.Chunk0063` | 0:13.96 | 7.865 |
| `Order13.Chunk0064` | 0:13.16 | 7.748 |
| `Order13.Chunk0065` | 0:38.07 | 11.182 |
| `Order13.Chunk0066` | 0:31.18 | 10.156 |
| `Order13.Chunk0067` | 0:32.60 | 10.295 |
| `Order13.Chunk0068` | 0:22.59 | 9.065 |
| `Order13.Chunk0069` | 0:28.77 | 9.896 |
| `Order13.Chunk0070` | 0:20.18 | 8.684 |
| `Order13.Chunk0071` | 0:19.96 | 8.724 |
| `Order13.Chunk0072` | 0:19.25 | 8.622 |
| `Order13.Chunk0073` | 0:24.25 | 9.457 |
| `Order13.Chunk0074` | 0:27.26 | 9.755 |
| `Order13.Chunk0075` | 0:31.68 | 10.178 |
| `Order13.Chunk0076` | 0:19.08 | 8.511 |
| `Order13.Chunk0077` | 0:21.97 | 8.926 |
| `Order13.Chunk0078` | 0:16.66 | 8.207 |
| `Order13.Chunk0079` | 0:19.97 | 8.641 |
| `Order13.Chunk0080` | 0:14.86 | 7.997 |
| `Order13.Chunk0081` | 0:33.68 | 10.541 |
| `Order13.Chunk0082` | 0:28.08 | 9.575 |
| `Order13.Chunk0083` | 0:24.98 | 9.370 |
| `Order13.Chunk0084` | 0:20.97 | 8.765 |
| `Order13.Chunk0085` | 0:23.38 | 9.174 |
| `Order13.Chunk0086` | 0:15.67 | 8.057 |
| `Order13.Chunk0087` | 0:16.57 | 8.192 |
| `Order13.Chunk0088` | 0:14.87 | 7.937 |
| `Order13.Chunk0089` | 0:20.37 | 8.708 |
| `Order13.Chunk0090` | 0:20.07 | 8.662 |
| `Order13.Chunk0091` | 0:18.77 | 8.474 |
| `Order13.Chunk0092` | 0:17.37 | 8.311 |
| `Order13.Chunk0093` | 0:18.08 | 8.360 |
| `Order13.Chunk0094` | 0:13.37 | 7.688 |
| `Order13.Chunk0095` | 0:16.28 | 8.157 |
| `Order13.Chunk0096` | 0:11.26 | 7.455 |
| `Order13.Chunk0097` | 0:25.19 | 9.413 |
| `Order13.Chunk0098` | 0:18.16 | 8.390 |
| `Order13.Chunk0099` | 0:33.41 | 10.147 |
| `Order13.Chunk0100` | 0:23.32 | 8.931 |
| `Order13.Chunk0101` | 0:20.18 | 8.621 |
| `Order13.Chunk0102` | 0:16.49 | 8.186 |
| `Order13.Chunk0103` | 0:17.87 | 8.351 |
| `Order13.Chunk0104` | 0:14.57 | 7.918 |
| `Order13.Chunk0105` | 0:19.68 | 8.567 |
| `Order13.Chunk0106` | 0:17.17 | 8.272 |
| `Order13.Chunk0107` | 0:18.97 | 8.461 |
| `Order13.Chunk0108` | 0:14.78 | 7.925 |
| `Order13.Chunk0109` | 0:16.67 | 8.255 |
| `Order13.Chunk0110` | 0:14.96 | 7.993 |
| `Order13.Chunk0111` | 0:13.97 | 7.843 |
| `Order13.Chunk0112` | 0:13.36 | 7.696 |
| `Order13.Chunk0113` | 0:20.66 | 8.750 |
| `Order13.Chunk0114` | 0:21.05 | 8.740 |
| `Order13.Chunk0115` | 0:14.65 | 7.930 |
| `Order13.Chunk0116` | 0:13.86 | 7.828 |
| `Order13.Chunk0117` | 0:14.45 | 7.918 |
| `Order13.Chunk0118` | 0:12.85 | 7.716 |
| `Order13.Chunk0119` | 0:13.35 | 7.794 |
| `Order13.Chunk0120` | 0:11.05 | 7.480 |
| `Order13.Chunk0121` | 0:15.75 | 8.152 |
| `Order13.Chunk0122` | 0:13.26 | 7.776 |
| `Order13.Chunk0123` | 0:13.77 | 7.836 |
| `Order13.Chunk0124` | 0:10.86 | 7.413 |
| `Order13.Chunk0125` | 0:11.66 | 7.519 |
| `Order13.Chunk0126` | 0:10.97 | 7.420 |
| `Order13.Chunk0127` | 0:11.26 | 7.443 |
| `Order13.Chunk0128` | 0:09.75 | 7.222 |
| `Order13` | 0:06.36 | 6.924 |
| `All` | 0:06.36 | 6.990 |

## Scope and limitations

This is an unconditional bound through order 13, not exact
classification of the 28 known starts, not a proof of the eventual Wall,
and not a proof of the finiteness of A141399. The existing exhaustive
catalogue uses native computation and is not a dependency of the
audited production bounds. Exact classification will require a
strengthened checker or another kernel-only classification proof and a
proof that the 28 known starts satisfy the required membership and order
conditions. Clean local reproduction and independent-kernel verification
remain outstanding.
