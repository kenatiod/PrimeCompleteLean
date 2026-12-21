#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
for part in Scan Hybrid Hybrid35 Hybrid39 Hybrid45 Hybrid51 HybridAbove13; do
  mod=PrimeComplete.Mitm.$part
  /usr/bin/time -f "$part build %e %M" lake build "+$mod"
  /usr/bin/time -f "$part replay %e %M" lake env leanchecker -v "$mod"
done
lake env lean research/mitm/HybridAudit.lean | tee hybrid.log
python3 scripts/check_axioms.py root hybrid.log --policy research/mitm/hybrid.json --report hybrid-report.json
