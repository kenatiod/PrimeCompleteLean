# Indexed threshold chunks

The index selects left or right at each prefix step by comparison
with 2^(remaining depth). The membership equivalence proves complete
coverage without constructing a list in each certificate module.
IndexChecks covers a half-open interval. Singleton and append
theorems combine independent certificates into an exact full range.

Block 22–23 benchmark: T=2^73, 13 branch levels, 8192 leaves.
The monolithic proof and four independently compiled depth-two
chunks prove the same exclusion. Each chunk has 2048 leaves.
All constants are checked in Lean. No native evaluation is used.
Local heartbeat limits are finite (20M monolithic, 10M per chunk);
these are initial experimental limits, not calibrated performance
budgets. CI module times are useful but may be affected by parallelism.
Peak RSS and isolated wall-clock measurements remain to be collected.

The index coverage equivalence does not assert uniqueness of residues
for arbitrary invalid step lists; soundness requires valid prefixes
and suffixes. Full index range coverage is checked by the assembly
theorem, not by trusting a manifest or generator.
