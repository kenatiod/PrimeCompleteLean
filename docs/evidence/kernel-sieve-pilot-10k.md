# Independent kernel sieve: 10,000-start benchmark

2026-12-10 UTC. **PASS**.

- Tested commit: `9c834a091d33ee782436937c2c5262e1546c4278`.
- Lean `v4.33.0-rc1`; Mathlib `6c5a9081e9b704f0d366214e1fd5e68e1538a4b2`.
- [Benchmark source](https://github.com/kenatiod/PrimeCompleteLean/blob/9c834a091d33ee782436937c2c5262e1546c4278/PrimeComplete/Track0/KernelSievePilot10k.lean).
- [Run 48660924245](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/48660924245), job 149561296841.

The theorem `pilot_high_10k : chunk 623556 10000 = [633555]`
compiled using `decide +kernel`. It establishes an exact filtered-list
equality over the inclusive interval 623556–633555.

| Command | Tested starts | Wall time | Peak RSS (KiB) |
|---|---:|---:|---:|
| Original two-interval pilot | 2000 | 6.25 s | 6986328 |
| Final 10000 starts | 10000 | 12.70 s | 8025720 |

These GNU time measurements include startup, imports and axiom printing.
The two commands ran separately on the same runner.

Verbatim audit summary:
```text
PrimeComplete.Track0.KernelSieve.pilot_high_10k: propext
Audited 5/5 declarations; 0 use approved native computation.
```

The preceding attempt at commit 76f1a8493ae62e7a70373300dc80644b82ad4fdc
(run 48660210717) failed because a docstring preceded a scoped
`set_option` command. The exact parser error was:
```text
PrimeComplete/Track0/KernelSievePilot10k.lean:6:57: error: unexpected token 'set_option'; expected 'lemma'
```
The corrected run had no such error and passed the strict audit.

The full search uses 63 chunks of 10000 and one of 3555, with a
structural interval-assembly proof. This pilot does not establish the
full catalogue or its combination with the Pell bound.
