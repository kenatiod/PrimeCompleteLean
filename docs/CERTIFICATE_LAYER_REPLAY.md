# Unconditional certificate layer and cross-runner replay pilot

Remove the unused Track1.ExactThreshold import from ThresholdCut.
No certificate statement, allocation checker or CRT data changes.
The source-only lint checks every certificate module for a transitive
Track1 import and checks push and PR trigger coverage for both distributed
assemblies. Ordinary root CI rebuilds blocks 20–34; distributed CI rebuilds
35–44 with their dedicated axiom policies. The lint assumes the repository's
current single-line Lean import syntax and literal workflow path patterns.

Block 39 now has a second job matrix. Each replay job starts from a fresh
checkout and pinned dependencies, validates and downloads the corresponding
producer shard, replays each exact compiled chunk using leanchecker, and
uploads a receipt tied to the producer manifest SHA256. Assembly requires
all 16 matching receipts before checking groups and the headline theorem.
Different hosted jobs provide separate execution environments, not a
different kernel or a guarantee against a compromised CI service.
Producer and consumer replay are both required; no source rebuilding of
downloaded chunks is used. Source replay remains available.

Compare the module build times against run 49197249151 (representative
shard 0 mean 9.65 s). This comparison is across hosted runners, not a
controlled paired benchmark. Mathlib is already broadly imported via
Core.PrimeComplete, so removing the unused Track1 import need not reduce
Mathlib memory materially. Scheduled-failure notifications remain to
be confirmed. Blocks 45–58 and final conditional closure are not included.

## Review follow-up
The import scanner now rejects recognized import commands after the header
ends, including those following an unsupported module header. It scans
certificate subdirectories recursively and requires every Block*Assembly
to be registered either in the ordinary root build or a distributed
workflow. Root block 20 is separately checked via ThresholdCut.
Block 35 also has a four-job independent replay matrix and four required
manifest-bound receipts, using the same trust boundary as block 39.
The optional Spine decomposition is deferred to avoid an unrelated API
refactor. Scheduled workflow notifications remain a maintainer check.
