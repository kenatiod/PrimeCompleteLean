# Eleven more order-13 parity exclusions

This research extension starts from the 273 rows left by the tests in the frozen Pell submission. It lives in a separate namespace and imports only Mathlib. Neither the submission nor its counts change.

Claude identified the eleven parameters in a continued-fraction survey. ChatGPT reproduced the survey, supplied the argument using any positive witness and prepared the Lean certificates for Ken Clements’s prime-complete research program.

## Why one witness suffices

For a fundamental Pell unit f, write x(n) for the first coordinate of its nth power. Multiplication and the norm equation give

    x(n+2) + x(n) = 2 x(n+1) x(1).

Thus x(2k) is odd and x(2k+1) has the parity of x(1). By Mathlib’s power theorem, a solution with positive x and nonnegative y is a natural power of f. If that solution has even x, it proves x(1) even. No minimality check or bound on the exponent is needed.

For example, 37517343436² − 134504979455 × 102297² = 1. The first coordinate is even. For this parameter no odd index can have x(n) = 2m+1, regardless of smoothness or coverage.

## Statements in Parity11.lean

* `even_fundamental_of_witness` proves the general criterion.
* `even_base` applies eleven explicit integer certificates checked with `decide +kernel`.
* `no_odd_index` and `no_index_one` exclude the corresponding first coordinates for all eleven parameters.
* `census` checks eleven distinct parameters in the 273-row list, a filtered length of 262, and 598 − 262 = 336.

The theorem `frozen_rows` proves equality by reflexivity with the imported Challenge list. The theorem `frozen_census` transfers the counts to that definition. CI checks its axioms separately because the imported Challenge includes intentional proof holes. The enumeration of the 598 and the earlier 325 exclusions remain in the preceding project. The new arithmetic count does not reprove those results. The 262 are unresolved by these tests. The separate order-13 exclusion still applies. Even indices require a separate argument.

## Reproduction

From the repository root with elan, Python 3, Bash and sha256sum, stage a temporary Mathlib project using the same manifest as the original proof.

```bash
set -euo pipefail
(cd challenge && sha256sum -c frozen.sha256)
python3 research/parity11/check.py
python3 research/parity11/reproduce.py
work=$(mktemp -d)
cp challenge/{lean-toolchain,lake-manifest.json} "$work/"
cp challenge/full.toml "$work/lakefile.toml"
cp research/parity11/Parity11.lean "$work/"
(cd "$work" && lake exe cache get && lake env lean Parity11.lean | tee parity.log)
python3 research/parity11/check.py "$work/parity.log"
```

The optional continued-fraction script regenerates the witnesses from all 273 rows. Lean checks the witnesses without running Python. The axiom audit applies to the five statements above.

To check the bridge in the same temporary directory, continue with

```bash
cp challenge/Challenge.lean research/parity11/FrozenLink.lean "$work/"
cd "$work"
lake env lean -o Parity11.olean Parity11.lean
lake env lean -o Challenge.olean Challenge.lean
lake env bash -c 'export LEAN_PATH=".:$LEAN_PATH"; lean FrozenLink.lean' | tee link.log
grep -Fx "'PrimeComplete.Parity11.frozen_census' depends on axioms: [propext, Quot.sound]" link.log
```
