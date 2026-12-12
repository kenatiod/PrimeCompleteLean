# Kernel-only production verification

The production LC Solver v7 archive remains pinned at
`0999c433fbb2649b2b499dc25279eb69cbe5a2f3`.
Run in a clean checkout (the importer refuses to overwrite generated modules):

```sh
python3 scripts/import_pell_certificates.py --archive /path/to/Certificates_v7 --max-order 13 --kernel-only
python3 scripts/validate_generated_sources.py PrimeComplete/Certificates/Generated/Through13
lake build +PrimeComplete.Certificates.Generated.Through13.All
lake env lean PrimeComplete/Certificates/Generated/Through13/Audit.lean | tee kernel-axioms.log
python3 scripts/check_axioms.py root kernel-axioms.log --policy PrimeComplete/Certificates/Generated/Through13/axiom_policy.json
```

For memory-constrained machines, build each chunk and each order in sequence,
as in the kernel production workflow, rather than building All from scratch
in parallel. The generated policy permits no native computation axioms.
The native mode remains available for legacy verification. The kernel-only production verification through order 13 has succeeded.

The verified unconditional Pell bound is m <= 633555 for every prime-complete pair of orders 1–13. Here the cap is the d-smooth part of a Pell y-coordinate, not an index cap: the smooth fundamental y-coordinate divides it by Størmer's lemma and coprimality of the remaining cofactor. Structural mask coverage and divisors of the cap are checked by Lean.

## Complete kernel classification

The December 10 [assembly run](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/48686817372) also verified the complementary kernel sieve and assembled the unconditional classification through order 13 and conditional global closure under the Wall. See [the mathematical note](docs/A141399.md).

After generating the Pell modules as above, generate the sieve and build/audit the headline declarations:

```sh
python3 scripts/generate_kernel_sieve.py
python3 scripts/validate_generated_sources.py PrimeComplete/Track0/SieveGenerated
lake build +PrimeComplete.Track0.SieveGenerated.All
lake env lean PrimeComplete/Track0/SieveGenerated/Audit.lean | tee sieve-axioms.log
python3 scripts/check_axioms.py root sieve-axioms.log --policy PrimeComplete/Track0/SieveGenerated/axiom_policy.json
lake build +PrimeComplete.OEIS.A141399Kernel
lake env lean PrimeComplete/OEIS/A141399KernelAudit.lean | tee headline-axioms.log
python3 scripts/check_axioms.py root headline-axioms.log --policy scripts/a141399_kernel_policy.json
```

Use a shell with pipefail enabled so failed Lean commands cannot be masked by tee. For sequential memory-conscious builds and the exact pinned archive checkout, follow the [assembly workflow](.github/workflows/kernel-a141399-assembly.yml). The original Track 0 native catalogue is not converted by this workflow; the new kernel sieve supplies the bounded catalogue separately.

The December 10 full audit passed 810 Pell and 14 assembly declarations with zero native computation dependencies in those audits. The [December 11 full kernel verification](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/48838592589) repeated both certificate families and passed 810 Pell and 20 assembly declarations, again with zero native computation dependencies. The added corollaries unconditionally exclude orders 9–13 and prove that any new A141399 start must have order at least 14. The generated-source lexical guard now restricts imports, options, identifiers and command syntax before certificate compilation; it rejects unknown syntax rather than permitting it. This is defense in depth, not a Lean parser or a proof that all possible bypasses are excluded. The source manifest workflow records exact SHA-256 digests of generated Lean files and generated axiom policies before compilation and checks them again after verification. Independent kernel replay remains outstanding. Claude Opus 5.5 independently reviewed the mathematical milestone and clarified the divisor-cap soundness argument, complementary certificate roles and remaining verification safeguards. See [credits and review](docs/A141399.md#attribution-and-review).

## Generated-source identity

The full assembly workflow uploads `generated-sources.sha256`, `source-manifest.log`, the repository commit and the pinned archive commit with its verification evidence. The manifest covers both complete generated source trees (including their two audit policies). Paths are repository-relative and sorted; generators explicitly write UTF-8/LF bytes across platforms. The hash does not certify proof correctness or replace the kernel/axiom checks. To compare independently regenerated files with a reference manifest downloaded from the successful run, use:

```sh
python3 scripts/source_manifest.py check generated-sources.sha256 PrimeComplete/Certificates/Generated/Through13 PrimeComplete/Track0/SieveGenerated
```

To create a new local manifest instead, use `write` in place of `check` and a new filename. A mismatch (including added or missing files) is a failure, not an instruction to replace the reference. The reference manifest must be obtained from the intended verified commit/run; a locally created hash alone is not evidence of independent identity.
