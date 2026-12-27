# A141399: conditional cutoff-41 closure (R13)

The Lean 4 kernel and independent `leanchecker` replay verified the following
conditional result: for every positive integer m with
P = GPF(m(m+1)) > 41, assume

    log m <= (67/20) P^(2/3) - 27/2.

Under that single mathematical hypothesis, OEIS A141399 is exactly its 28
known starts and its greatest term is 633555. **This is not an unconditional
termination proof.** Exhaustive external Pell computations for P = 43, 47,
53 and 59 support the envelope there; they are not formal Lean proofs of
the envelope. The envelope above 59 remains conjectural. The Wall is not
an additional hypothesis.

- Certified proof head:
  [cf9d1b3](https://github.com/kenatiod/PrimeCompleteLean/commit/cf9d1b3191575f6a3a87239075821649b052d41f).
- Passing [closure verification run 49971859839](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/49971859839)
  and [witness verification run 49971859847](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/49971859847).
- All three headline declarations use only `propext`, `Classical.choice`
  and `Quot.sound`. No native-computation axioms or `sorryAx` are allowed.
- Independent source/dependency review: Claude Opus 5.5 (Anthropic);
  mathematical and Lean development: Ken Clements and ChatGPT (OpenAI, GPT-6),
  with Claude's constructive assistance.
- [The mathematical statement and coverage](https://github.com/kenatiod/PrimeCompleteLean/blob/A141399-R13-closure-v1/docs/R13_CLOSURE.md).
- [Independent reproduction instructions](https://github.com/kenatiod/PrimeCompleteLean/blob/A141399-R13-closure-v1/reproduce/r13/README.md).

## Evidence package

The release preserves exactly 366 original GitHub Actions ZIP archives
from six successful runs (45,222,599 bytes before outer ZIP overhead):
producer shards, corresponding independent replay receipts and groups,
block final audits, final closure audit, and low-order R13 witness audit.
The attached archive manifest records every original run, artifact ID,
size and SHA-256, as well as the proof checkout/tree, toolchain,
Mathlib and LC_Solver commit pins. The accompanying SHA-256 file
identifies the outer bundle.

The milestone verification reused the independently replayed CRT leaf
artifacts from the four pinned historical block runs; it reassembled and
replayed their top layers and the final R13 headline. This is not a fresh
rebuild of every leaf on the milestone runner. Archive hashes and receipts
preserve that evidence and enable the same checked reuse; they are not
themselves mathematical proofs. An independent from-source route using
the committed proof sources is documented for readers who do not wish to
trust the earlier compiled artifacts. Archived replay uses the original
strict checks and expects a compatible Linux environment; source
verification is computationally expensive.

The tagged documentation/release tooling adds no changes to the verified
Lean proof, its certificate generators, audit policies or toolchain.
