# Independent kernel sieve pilot

2026-12-10 UTC. **PASS**.

- Tested repository commit: `18cd968a81417016507021f4b9f2b9ae4d70747a`.
- Lean `v4.33.0-rc1`; Mathlib `6c5a9081e9b704f0d366214e1fd5e68e1538a4b2`.
- [Correctness proof and algorithm](https://github.com/kenatiod/PrimeCompleteLean/blob/18cd968a81417016507021f4b9f2b9ae4d70747a/PrimeComplete/Track0/KernelSieve.lean).
- [Pilot statements](https://github.com/kenatiod/PrimeCompleteLean/blob/18cd968a81417016507021f4b9f2b9ae4d70747a/PrimeComplete/Track0/KernelSievePilot.lean).
- [Pilot run 48658054711](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/48658054711), job 149551139045.
- [General library run 48658054589](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/48658054589), job 149551137810.

The structurally recursive sieve has a proved equivalence between
its Boolean result and prime completeness of consecutive products
for positive starts at most 633555. Prime stripping uses fuel 39;
the first eleven primes suffice by the proved twelfth-primorial
cutoff. The sieve has no dependency on Pell or Størmer machinery.

## Pilot

Two exact list equalities were checked using `decide +kernel`.

| Range (inclusive) | Tested starts | Accepted starts |
|---|---:|---|
| 1–1000 | 1000 | 1, 2, 3, 5, 8, 9, 14, 15, 20, 24, 35, 80, 125, 224, 384, 440, 539, 714 |
| 632556–633555 | 1000 | 633555 |

GNU time for the single command checking both intervals and printing
the axioms: **5.09 seconds**, maximum resident set size **7378356 KiB**
(7.037 GiB). The measured time includes imports, startup and audit
output; it is not a pure sieve runtime. No reliable full-range
extrapolation yet.

## Audits

Relevant verbatim log text (timestamp prefixes removed):

```text
'PrimeComplete.Track0.KernelSieve.pairSieve_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrimeComplete.Track0.KernelSieve.mem_chunk' depends on axioms: [propext, Quot.sound]
'PrimeComplete.Track0.KernelSieve.pilot_low' depends on axioms: [propext]
'PrimeComplete.Track0.KernelSieve.pilot_high' depends on axioms: [propext]
Audited 4/4 declarations; 0 use approved native computation.
```

The general library compiled 8741 jobs and its root audit passed
271/271 declarations, with 19 previously permitted native-computation
dependencies outside the strict sieve scope.

## Limitations

The complete interval 1–633555 has not yet been checked by this
sieve. The next benchmark should test a 10000-start chunk to evaluate
scaling and memory. The final classification and conditional
closure statements still need assembly and strict audit. Independent
local and independent-kernel reproduction remain outstanding.
