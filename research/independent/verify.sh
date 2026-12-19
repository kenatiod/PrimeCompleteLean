#!/usr/bin/env bash
set -euo pipefail
sha256sum -c frozen.sha256
python3 audit.py | cmp - Check.lean
if [[ "${CACHE_READY:-0}" != 1 ]]; then lake exe cache get; fi
lake build Challenge Solution 2>&1 | tee build.log
lake env lean Check.lean | tee audit.log
python3 audit.py audit.log
sha256sum -c frozen.sha256
CACHE_READY=1 bash scripts/verify-comparator.sh 2>&1 | tee comparator.log
for name in con-ron nanoda 'Lean default'; do
  grep -Fq "$name kernel accepts the solution" comparator.log
done
grep -Fq 'Your solution is okay!' comparator.log
sha256sum -c frozen.sha256
