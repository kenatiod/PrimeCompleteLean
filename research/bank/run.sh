#!/usr/bin/env bash
set -euo pipefail
lake build PrimeComplete.PrimorialPairs PrimeComplete.Track0.Multisets PrimeComplete.Track0.A403173 PrimeComplete.Track0.Structural
lake env lean research/bank/Audit.lean 2>&1 | tee bank.log
python3 research/bank/check.py bank.log
