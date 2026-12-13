# Threshold tree cuts and first production pilot

The prefix step list generates the frontier deterministically.
cut_sound combines all generated frontier exclusions into the root.
cut_exclusion checks the common suffix once and requires a proof of
checker success at every generated frontier residue. The frontier
length is exactly 2^depth; canonical residues are proved, not assumed.
The pilot tests a two-chunk assembly, malformed coefficients,
repeated prime, and a non-descending proper support subset.

The unpartitioned production pilot at order 20 checks T=2^65 using
12 descending primes in the branch list and all 20 at terminal nodes.
It has 8190 non-root nodes and 4096 leaves. Its coefficients are
computed externally but validated in Lean. No timing or resource
estimate is claimed until actual CI completes. Chunk size remains open.
