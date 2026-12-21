#!/usr/bin/env bash
# Run from any directory in this checkout. No old Block35–51 assemblies.
set -euo pipefail
cd "$(dirname "$0")/../.."
mode=${1:-all}
case "$mode" in
  35|39|45|51) modules=(Scan "Block$mode") ;;
  all) modules=(Scan Block35 Block39 Block45 Block51 Above13) ;;
  *) echo "usage: bash research/mitm/verify.sh [35|39|45|51|all]" >&2; exit 2 ;;
esac
out=".lake/mitm-evidence/$mode"
mkdir -p "$out"
git rev-parse HEAD | tee "$out/revision.txt"
lake env lean --version | tee "$out/lean.txt"
for part in "${modules[@]}"; do
  name="PrimeComplete.Mitm.$part"
  (time lake build "+$name") 2>&1 | tee "$out/$part-build.log"
  (time lake env leanchecker -v "$name") 2>&1 | tee "$out/$part-replay.log"
done
if [[ "$mode" == all ]]; then
  lake env lean research/mitm/Audit.lean 2>&1 | tee "$out/audit.log"
  python3 scripts/check_axioms.py root "$out/audit.log" --policy research/mitm/policy.json --report "$out/audit.json"
else
  printf 'import PrimeComplete.Mitm.Block%s\nset_option pp.fullNames true\n#print axioms PrimeComplete.Mitm.block%s_indexed\n' "$mode" "$mode" > "$out/One.lean"
  python3 - "$mode" "$out" <<'PY'
import json,sys
from pathlib import Path
mode, out = sys.argv[1:]
p = json.loads(Path("research/mitm/policy.json").read_text())
name = "PrimeComplete.Mitm.block" + mode + "_indexed"
assert p["packages"]["root"][name] == []
p["packages"]["root"] = {name: []}
Path(out, "one.json").write_text(json.dumps(p))
PY
  lake env lean "$out/One.lean" 2>&1 | tee "$out/audit.log"
  python3 scripts/check_axioms.py root "$out/audit.log" --policy "$out/one.json" --report "$out/audit.json"
fi
