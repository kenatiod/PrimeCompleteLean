# Per-order certificate verification

The required milestone is orders 1–13, 16,369 rows. Orders 14–18
(507,899 more rows) are optional. No higher-order data is required to
start the order-13 verification.

The per-order architecture follows Ken Clements's draft, with a
chunk-level extension. Each chunk checks both arithmetic row validity
and equality of its actual parameter list to the explicit identifier
list. The parameter-bound theorem retains only the latter list.
The order module combines these results and checks coverage of its
entire required parameterSpace independently. The assembly of all orders
uses ordinary theorem application. No wall or no-reentry hypothesis is
needed for the finite certification itself.

## Reproduce from the LC Solver archive

From the PrimeCompleteLean root, after this PR is verified:

```sh
python3 scripts/import_pell_certificates.py --archive /path/to/LC_Solver/certificates/v7 --max-order 13
lake build +PrimeComplete.Certificates.Generated.Through13.All
set -o pipefail
lake env lean PrimeComplete/Certificates/Generated/Through13/Audit.lean 2>&1 | tee axiom-order13.log
python3 scripts/check_axioms.py root axiom-order13.log --policy PrimeComplete/Certificates/Generated/Through13/axiom_policy.json --report axiom-order13.json
```

The importer requires every shard through the requested order, checks
metadata and SHA-256, rejects incomplete/corrupted data, and never
overwrites an existing generated directory. The full order-18 summary is
not required. Default one input shard per Lean module; change with
--group-shards to trade off parallelism and module overhead. For default
v7 shard size 64 this creates 260 chunks through order 13.

The generated All.lean contains all_orders : OrderBound 13 633555
and smallOrderCertificate_proved : SmallOrderCertificate. The generated
audit policy explicitly names every chunk and coverage native decision
and their audited consumers. Review it before accepting the result.
The generated data and audit are separate from the ordinary root policy;
the generated modules are not imported by the root library until the
actual archive has been verified and reviewed. CI exercises the same
importer and assembly on a tiny fixture covering orders 1–2.

The coverage procedure still uses Finset subset checking on the
small parameter identifiers. It may need optimization for the
higher orders. No timing or storage estimate is asserted until
actual order-13 data are tested. If necessary a verified mask-interval
coverage routine can replace it without changing OrderBoundAt.
