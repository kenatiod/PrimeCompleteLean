# Finite inner ceilings by parameter

The checked target for each d is the predicate Bounded from InnerBlock.
It covers every positive m with m(m+1)=dz² whose support is contained in
the 43 primes through 191 and includes at most five primes above 3.
The conclusion is m ≤ 25,632,980,991, with no input height bound.

The full replay regenerates the parameter input, partitions it according
to the pinned manifest and rebuilds the Lean source for each part. Each
of 16 jobs processes one residue class of module numbers in order.
Only a matching source digest is accepted. Each module is a separate
Lean invocation. Every batch must print exactly its expected name with
only the three standard axioms allowed. Reconciliation requires every
module once, assigned to the right job and with the right counts and digest.

To replay locally, stage the project as in inner-replay.yml and place the
pinned manifest and regenerated newrows in the standalone directory.
Compile generate.cpp there as generate, then use

```sh
export PYTHONPATH=../research/inner-cert
lake env python3 ../research/census-replay/run.py 0 16
```

Change 0 to the other residues through 15. Use a fresh directory per
concurrent worker. After copying verified-* into one directory alongside
manifest and newrows, run the same script with arguments collect 16.
For one module use its zero-based number and 725 as arguments instead.
The --sources option only tests regeneration and never writes a receipt.

The individual module theorems refer directly to their lists of parameters.
The reconciliation is an external audit. It does not prove in Lean that
the parameter construction covers every admissible inner support or that
the resulting bound excludes the stated outer family. Those require
separate theorems. This is a research build with Lean's kernel only.
