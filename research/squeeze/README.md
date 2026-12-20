# Cubic smoothness and the omission bound

This research module extends the cubic descent of bf26a64. It leaves both frozen
Challenges and their Solutions unchanged. The definitions use integral Pell
coordinates, an arbitrary finite support S and a signed outer multiplier z.

## Mathematical content

Assume an odd witness a > 2, b > 0 with a² − D b² = 4. Put N(k) = 4k(k+1) − 3.
The theorem smooth_iff_inner says that a positive S-smooth pair m(m+1) = D z²
exists exactly when some positive k satisfies all three conditions

- k(k+1) is S-smooth,
- N(k) is S-smooth,
- N(k) = D e² for a positive integer e.

The forward argument uses fundamental_cube from CubicRoot. Given the root
trace 2k+1 of the fundamental unit, inner_divides proves that N(k) times
the square of k(k+1) divides **every** outer product on this branch.
The reverse construction in outer_identity gives m = (2k−1)(k+1)² and
m+1 = (2k+3)k². No coverage, squarefreeness or supplied Pell index is needed.
The lemma inner_eligible uses the project's character theorem to put each
prime above 3 of k(k+1) in the eligible set and to exclude it from e.

For the squeeze, take S to be the first s primes, A the primes of D and T
the first s−j primes. The lemma initial_product_le compares products by
cancelling the intersection and pairing the remaining factors by size.
It works for general finite sets separated by a threshold c. If A omits at
most j elements of S, its product is at least the product of T.

The theorem omission_squeeze excludes the branch given an upper bound K
for every positive inner pair supported on the allowed set and a gap
4(K+1)² ≤ product(T). The separate gap18 calculation checks the numerical
inequality for K = 25,632,980,991 and T the first eighteen primes.

## Verification boundary

The numerical gap alone does not establish the inner ceiling. In applying
the six-omission computation one must also justify its support partition
(including the five-prime extension) and prove the complete inner enumeration.
Neither that enumeration nor the separate D⁵ scan is assumed as a Lean axiom
or claimed here as a verified result. No assertion about all higher levels
or A141399 termination follows.

## Local replay

From a clean repository root, with the pinned Lean toolchain available, run

```bash
set -euo pipefail
bash research/cubic/stage.sh standalone
cp research/squeeze/CubicSqueeze.lean standalone/PrimeComplete/Track2/
cd standalone
lake exe cache get
lake build PrimeComplete.Track2.CubicSqueeze
sed -i.bak "s/mods=.*/mods=['CubicSqueeze']/;s/Track2.CubicRank/Track2.CubicSqueeze/" audit.py
echo "norm_cast outer_identity inner_eligible inner_divides smooth_iff_inner initial_product_le omission_squeeze gap18" > theorems.txt
python3 audit.py > Audit.lean
lake env lean Audit.lean | tee audit.log
python3 audit.py audit.log
```

The workflow checks the exact eight names and permits only propext,
Classical.choice and Quot.sound. This is a research build without a separate
Comparator or external-kernel replay.
