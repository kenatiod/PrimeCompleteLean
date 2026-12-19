#!/usr/bin/env bash
set -euo pipefail
lake build PrimeComplete.Track2.Catalogue
python3 audit.py > Audit.lean
lake env lean Audit.lean | tee audit.log
python3 audit.py audit.log
sha256sum -c targets.sha256
lake build Challenge Solution
CACHE_READY=1 bash scripts/verify-comparator.sh 2>&1 | tee comparator.log
for name in con-ron nanoda 'Lean default'; do
  grep -Fq "$name kernel accepts the solution" comparator.log
done
grep -Fq 'Your solution is okay!' comparator.log
sha256sum -c targets.sha256
