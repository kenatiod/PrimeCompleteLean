# A141399 conditional results — verification record

December 6, 2026; reproduction status updated December 7, 2026.

The verified result is conditional on the Wall, not a proof of the Wall.

- Proof revision: [0bdfe41](https://github.com/kenatiod/PrimeCompleteLean/commit/0bdfe41199c76304e5f54c2b1dd6b0a7e4f0e4f6).
- LC Solver archive: [0999c43](https://github.com/kenatiod/LC_Solver/tree/0999c433fbb2649b2b499dc25279eb69cbe5a2f3/Certificates_v7).
- Lean: `leanprover/lean4:v4.33.0-rc1`.
- Mathlib: `6c5a9081e9b704f0d366214e1fd5e68e1538a4b2`.
- Final production CI: [run 47695213141](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47695213141), job 146226521578, success.
- Production verification: 16,369 rows, 260 chunks, 13 coverage checks;
  288/288 audited declarations, zero errors.
- Headline audit: 6/6 declarations, zero errors; terminal bound has 273
  approved native-decision owners, and classification, set equality, cardinality,
  greatest element and combined closure each have 274 (including the finite
  catalogue). The ordinary standard axiom policy is unchanged.
- The original ZIP artifact 16007651629 was downloaded and its SHA-256 checked:
  `e91f0503f7d50e824a2409aeae13c255c658605d061d4bfc469c66ffc1968d23`.
  [Original artifact](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47695213141/artifacts/16007651629)
  expires March 6, 2027. The mathematical portion of the job transcript is
  preserved here as [production-verification.log](production-verification.log).
  This transcript is not a byte-for-byte copy of the ZIP.

## Reproduction status

Launcher revision [a83fa2f](https://github.com/kenatiod/PrimeCompleteLean/tree/a83fa2f5eacf6caf07f97d1c0941944fb0d8239f/reproduce).
Both [push](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47697931893)
and [PR](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47697936598)
launcher smoke-test matrices passed on Linux, macOS and Windows. These
are driver startup tests, not full proof builds.

Ken Clements reports successful end-to-end local runs on macOS and Linux
on December 6, 2026, and a successful native Windows run (PASS) on
December 7, 2026. Individual local report files have not yet been
collected in the repository. All three OS reports concern the original
launcher revision. External SeqFan replication has not yet been reported.

See [reproduction instructions](../../reproduce/README.md).

## December 7: integrated Track 1 and production regression (PR #16)

- Mathematical revision: [`78b4226`](https://github.com/kenatiod/PrimeCompleteLean/commit/78b42263be12a2048be2787c5a018c40ce524e9e).
- Documentation revision: `cc3b7b5`; [integrated CI #47917639840](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47917639840).
- Principal audit: 220/220 declarations; all fifteen new declarations have only standard Lean axioms. The existing 19 declarations using approved native computations are unchanged in scope.
- [Production regression #47917519051](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47917519051), job 146971369069: 16,369 rows, 260 chunks, 288/288 production and 6/6 headline audits, all successful.
- The production archive and Lean/Mathlib pins are unchanged. The original launcher still reproduces the December 6 proof revision; the integrated Track 1 proof can be reproduced separately without the production archive.
- All eight integrated Lean/independent xyz workflows at the mathematical and documentation revisions passed. No independent external compilation has yet been confirmed.
