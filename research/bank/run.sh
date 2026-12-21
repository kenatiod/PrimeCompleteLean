#!/usr/bin/env bash
set -euo pipefail
for mod in PrimorialPairs Track0.Catalogue Track0.ForcedExtension Track0.Factorials Track0.Multisets Track0.A403173 Track0.Structural Track0.KernelSieveCatalogue Track1.EventualWall; do
  /usr/bin/time -v lake build "PrimeComplete.$mod"
done
lake env lean research/bank/Audit.lean 2>&1 | tee bank.log
python3 research/bank/check.py bank.log
