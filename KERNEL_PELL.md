# Kernel-only production verification

The production LC Solver v7 archive remains pinned at
`0999c433fbb2649b2b499dc25279eb69cbe5a2f3`.
Run in a clean checkout (the importer refuses to overwrite generated modules):

```sh
python3 scripts/import_pell_certificates.py --archive /path/to/Certificates_v7 --max-order 13 --kernel-only
lake build +PrimeComplete.Certificates.Generated.Through13.All
lake env lean PrimeComplete/Certificates/Generated/Through13/Audit.lean | tee kernel-axioms.log
python3 scripts/check_axioms.py root kernel-axioms.log --policy PrimeComplete/Certificates/Generated/Through13/axiom_policy.json
```

For memory-constrained machines, build each chunk and each order in sequence,
as in the kernel production workflow, rather than building All from scratch
in parallel. The generated policy permits no native computation axioms.
The existing default native mode is unchanged pending successful complete
kernel verification.

The target is the unconditional bound for every prime-complete pair of
orders 1–13 (start at most 633555). Exact catalogue classification and
independent-kernel comparison are separate milestones. In particular the
existing Track0 catalogue audit is not converted by this option.
