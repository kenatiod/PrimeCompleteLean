# Orders 14–25 and the finite part of the R13 envelope

These two computations have different external inputs. Neither needs the height-capped Pell archive.

1. Luca and Najman's [paper](https://web.math.pmf.unizg.hr/~fnajman/FLFNMC.pdf), [Math. Comp. 80 (2011)](https://doi.org/10.1090/S0025-5718-2010-02381-6), Theorem 1 and Corollaries 5–6, gives the maximum M = 9591468737351909375 for a start supported below 100. The substitution is x = 2m + 1, so x² − 1 = 4m(m+1). The largest odd x is 19182937474703818751. The pair attaining this has P = 79.
2. To verify the envelope separately for each P, we also use completeness of [Najman's odd table](https://web.math.pmf.unizg.hr/~fnajman/oddsort.txt). The script checks every supplied x for oddness, distinctness and smoothness and recomputes the per-P maxima. It cannot prove table completeness. The checked transcription has 13374 odd entries, SHA-256 `035f2e7342d11bb86d4b7dacad611e7adb5601f8e5352a1e525e0646ad0f4380` with one decimal integer per LF-terminated line. This is a file fingerprint, not a claim about the total number of solutions of both parities.

**Publication check outstanding.** Read the [2014 erratum, Math. Comp. 83, p. 337](https://doi.org/10.1090/S0025-5718-2013-02696-8) and verify which statements it affects before relying on these external inputs in print. The text was unavailable during this audit.

## Reproduction

From the repository root with Python 3.11 or later, run

```sh
python3 research/bank/orders.py
# To recompute the twelve maxima too, supply the author's odd table.
python3 research/bank/orders.py oddsort.txt
```

The CRT enumerator chooses either 0 or −1 modulo every prime through 43. These are the only possible residues of a covering start, by primality. It visits the positive members of every resulting progression up to and including M. For each start it strips all powers of those primes and requires a nonunit remainder. At each subsequent level, it drops starts missing the next prime and strips that prime from the rest. A remainder of 1 at any stage would give a prime-complete pair at that exact order.

| Order | 14 | 15 | 16 | 17 | 18 | 19 | 20–25 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Covering starts | 12011730 | 511138 | 19288 | 657 | 21 | 1 | 0 each |
| Exact hits | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

The 12542835 occurrences include repeats across levels. Given the maximum, this excludes orders 14–25. Combining with the separate order-13 theorem gives P ≥ 101 for any further start.

For each prime P from 43 to 97 the script uses the maximum start with **that exact greatest prime**. It exhibits t with t³ < 10⁹P² and sets b = 67t/20000 − 27/2 > 0. The degree-120 Taylor sum for exp(b) exceeds the maximum by exact rational arithmetic. Thus log m < (67/20)P^(2/3) − 27/2 throughout the tabulated range. Subject to the stated completeness input, the remaining R13 assertion is the same envelope for all pairs with P ≥ 101. Restricting the premise to prime-complete pairs would lose its independent mathematical content.
