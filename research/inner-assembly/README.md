# Six omissions at levels 24–43

Ken Clements · PrimeCompleteLean research branch · December 20, 2026

[SixCertified.lean](SixCertified.lean) proves the following finite family theorem.
Let S be the first s primes, with 24 ≤ s ≤ 43. Let D be squarefree, with prime
support inside S and at most six elements of S missing from that support.
Suppose a² − Db² = 4 for odd a > 2 and positive b. Then there are no m > 0
and signed integer z with m(m+1) = Dz² and all prime divisors of m(m+1) in S.
There is no upper bound on m and no assumption that the pair covers S.

The six omissions refer to D. This does not rule out all parameters at these
levels or prove the termination of A141399. There are no GRH, abc, Matveev,
archive completeness or assumed census premises in the headline theorem.

## Evidence and dependencies

- [Initial finite checks](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50687353309)
- [Fifty-module benchmark](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50690013327)
- [Full replay and join](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50691177372)
  at [0bba3c6](https://github.com/kenatiod/PrimeCompleteLean/commit/0bba3c6a8a9ee22ce2677c613e2969ac5d942ed7)
- [Assembly evidence ZIP](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50691177372/artifacts/17393384489)
  with SHA-256 e4989d486793d7447bd9e23287886def7aabd448880d556e3084135f59c69001.
  GitHub sign-in may be needed. The evidence artifact has 90-day retention.
  The 32 intermediate shard artifacts have seven-day retention.

The workflow checks all [33 generated source hashes](generated.sha256) on every runner.
[Small.lean](Small.lean) and [All.lean](All.lean) combine the support checks.
[Certificates.lean](Certificates.lean) is the exact generated join of the 725
subtrees. Every wrapper uses the original batch proofs and proves checked for
the corresponding named subtree of the shared CensusTree. The checker compiles
modules sequentially on each runner. Shard checksums are verified before import.
The final job uses Lean imports, which do not replay the proof bodies.
Independent kernel replay and Comparator on this assembled result remain outstanding.

The original assembly logs are [Small](Small.log), [All](All.log),
[Certificates](Certificates.log) and [SixCertified](SixCertified.log).
The printed axiom set for sixCertified is propext, Classical.choice and Quot.sound.
The completeness proof, the 725 certificate modules and 725 wrappers were rebuilt
together. The run did not reuse the pilot proofs.

## Reproduction

Run `python3 research/inner-assembly/audit.py` from the repository root.
This reconstructs the 1,450 per-module audit logs byte for byte from the
pinned manifest, standard axiom lines and [timing profile](profile.csv).
The digest covers their concatenation in lexicographic filename order.
Pass the downloaded evidence ZIP as an optional argument for comparison with the
original logs and 1,480 shard log checksums, including all 30 finite checks.
This is an evidence consistency check. To run Lean use the
[full workflow](../../.github/workflows/inner-assembly.yml) on this branch
or follow its commands in a clean checkout. The setup scripts stage a standalone
project and move the checkout's Lake files. Use a disposable checkout.
The workflow rebuilds the complete witness and target data from source.

The finite enumeration was independently reproduced by Claude according to the
project review. The Lean assembly and audit were implemented by GPT-6 for Ken
Clements. Claude's earlier source review predates the final assembly.
