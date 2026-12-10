# Complete independent kernel sieve catalogue

2026-12-10 UTC. **PASS**.

- Tested commit: `776aa056d7ce55e9951aaa941520716001f132aa`.
- Lean `v4.33.0-rc1`; Mathlib `6c5a9081e9b704f0d366214e1fd5e68e1538a4b2`.
- [Correctness proof](https://github.com/kenatiod/PrimeCompleteLean/blob/776aa056d7ce55e9951aaa941520716001f132aa/PrimeComplete/Track0/KernelSieve.lean).
- [Structural assembly](https://github.com/kenatiod/PrimeCompleteLean/blob/776aa056d7ce55e9951aaa941520716001f132aa/PrimeComplete/Track0/KernelSieveCatalogue.lean).
- [Generator](https://github.com/kenatiod/PrimeCompleteLean/blob/776aa056d7ce55e9951aaa941520716001f132aa/scripts/generate_kernel_sieve.py).
- [Workflow](https://github.com/kenatiod/PrimeCompleteLean/blob/776aa056d7ce55e9951aaa941520716001f132aa/.github/workflows/kernel-sieve-full.yml).
- [Run 48661577855](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/48661577855), job 149563590969.
- Run started 2026-12-10T22:21:59Z; final status updated 2026-12-10T22:38:09Z.
- All workflow steps including artifact upload succeeded.

## Certified result

All 633555 positive starts through 633555 were checked in 64 disjoint
adjacent half-open intervals: 63 of size 10000 and one of size 3555.
Each chunk proves exact filtered-list equality with the corresponding
part of the fixed known list. The general correctness equivalence
`pairSieve_spec` connects the Boolean computation with mathematical
prime completeness.

The assembly combines interval propositions with a common endpoint,
not computed lists; it does not evaluate a full-range filter.

```lean
theorem rangeCatalogue_append {lo mid hi : ℕ}
    (ha : RangeCatalogue lo mid) (hb : RangeCatalogue mid hi) :
    RangeCatalogue lo hi := by
  intro m hlo hhi
  by_cases h : m < mid
  · exact ha m hlo h
  · exact hb m (by omega) hhi
```

The generated declarations in namespace
`PrimeComplete.Track0.KernelSieve.Generated` include:

```lean
theorem finite_catalogue (m : ℕ) (hm : 0 < m) (hb : m ≤ 633555) :
    Brocard.PairPrimeComplete m ↔ m ∈ knownStarts

theorem bounded_catalogue :
    {m : ℕ | 0 < m ∧ m ≤ 633555 ∧ Brocard.PairPrimeComplete m} =
      {m : ℕ | m ∈ knownStarts}
```

The known list has 28 distinct entries (proved by
`PrimeComplete.Track0.KernelSieve.knownStarts_card`).

## Strict audit

Verbatim audit log (timestamp prefixes removed):

```text
PrimeComplete.Track0.KernelSieve.Generated.bounded_catalogue: propext, Classical.choice, Quot.sound
PrimeComplete.Track0.KernelSieve.Generated.finite_catalogue: propext, Classical.choice, Quot.sound
PrimeComplete.Track0.KernelSieve.Generated.fullRange: propext, Classical.choice, Quot.sound
PrimeComplete.Track0.KernelSieve.knownStarts_card: propext, Classical.choice, Quot.sound
Audited 137/137 declarations; 0 use approved native computation.
```

## Performance

The full assembly took 6.01 s (peak RSS 6797420 KiB). Maximum
RSS over all timed commands was 7.663 GiB
(`Chunk027`).
Slowest command: 0:16.47 (`Chunk001`).
Total timed sequential command wall time: 847.08 s.
These measurements include command startup, imports and build overhead;
RSS is per-command maximum, not aggregate system memory.

| Target | Wall time | Peak RSS (GiB) |
|---|---:|---:|
| `Chunk001` | 0:16.47 | 7.662 |
| `Chunk002` | 0:12.90 | 7.662 |
| `Chunk003` | 0:13.10 | 7.661 |
| `Chunk004` | 0:13.11 | 7.660 |
| `Chunk005` | 0:12.90 | 7.660 |
| `Chunk006` | 0:12.99 | 7.660 |
| `Chunk007` | 0:13.00 | 7.661 |
| `Chunk008` | 0:13.00 | 7.660 |
| `Chunk009` | 0:13.00 | 7.660 |
| `Chunk010` | 0:13.00 | 7.662 |
| `Chunk011` | 0:13.00 | 7.660 |
| `Chunk012` | 0:13.00 | 7.662 |
| `Chunk013` | 0:13.60 | 7.657 |
| `Chunk014` | 0:13.10 | 7.662 |
| `Chunk015` | 0:13.30 | 7.660 |
| `Chunk016` | 0:13.11 | 7.662 |
| `Chunk017` | 0:13.20 | 7.660 |
| `Chunk018` | 0:13.00 | 7.660 |
| `Chunk019` | 0:12.80 | 7.660 |
| `Chunk020` | 0:12.70 | 7.662 |
| `Chunk021` | 0:12.78 | 7.662 |
| `Chunk022` | 0:13.10 | 7.660 |
| `Chunk023` | 0:13.21 | 7.660 |
| `Chunk024` | 0:12.90 | 7.660 |
| `Chunk025` | 0:13.10 | 7.660 |
| `Chunk026` | 0:13.11 | 7.660 |
| `Chunk027` | 0:13.11 | 7.663 |
| `Chunk028` | 0:13.20 | 7.660 |
| `Chunk029` | 0:13.20 | 7.659 |
| `Chunk030` | 0:12.90 | 7.662 |
| `Chunk031` | 0:12.80 | 7.660 |
| `Chunk032` | 0:13.11 | 7.660 |
| `Chunk033` | 0:13.00 | 7.660 |
| `Chunk034` | 0:12.89 | 7.661 |
| `Chunk035` | 0:13.11 | 7.660 |
| `Chunk036` | 0:12.82 | 7.660 |
| `Chunk037` | 0:13.11 | 7.660 |
| `Chunk038` | 0:13.11 | 7.660 |
| `Chunk039` | 0:12.91 | 7.661 |
| `Chunk040` | 0:13.51 | 7.659 |
| `Chunk041` | 0:13.21 | 7.660 |
| `Chunk042` | 0:13.60 | 7.659 |
| `Chunk043` | 0:13.30 | 7.660 |
| `Chunk044` | 0:13.10 | 7.656 |
| `Chunk045` | 0:13.00 | 7.660 |
| `Chunk046` | 0:13.00 | 7.662 |
| `Chunk047` | 0:13.00 | 7.660 |
| `Chunk048` | 0:13.31 | 7.662 |
| `Chunk049` | 0:13.91 | 7.658 |
| `Chunk050` | 0:13.52 | 7.660 |
| `Chunk051` | 0:13.22 | 7.660 |
| `Chunk052` | 0:13.41 | 7.660 |
| `Chunk053` | 0:13.31 | 7.662 |
| `Chunk054` | 0:13.92 | 7.658 |
| `Chunk055` | 0:13.52 | 7.660 |
| `Chunk056` | 0:13.22 | 7.662 |
| `Chunk057` | 0:13.42 | 7.660 |
| `Chunk058` | 0:13.52 | 7.660 |
| `Chunk059` | 0:13.52 | 7.662 |
| `Chunk060` | 0:13.53 | 7.660 |
| `Chunk061` | 0:13.32 | 7.661 |
| `Chunk062` | 0:13.22 | 7.660 |
| `Chunk063` | 0:13.32 | 7.660 |
| `Chunk064` | 0:08.41 | 6.913 |
| `All` | 0:06.01 | 6.483 |

## Scope and limitations

This independent finite sieve uses neither Pell nor Størmer results.
It proves the bounded catalogue, including both directions of membership.
It is not by itself an order-13 classification or an unconditional
finiteness proof. The previously successful kernel-only Pell bound
through order 13 and the finite catalogue now need a combined theorem
and strict audit. For its reverse inclusion, the primorial cutoff
must also establish that every known start has order at most 13.
Clean local and independent-kernel reproduction remain outstanding.
