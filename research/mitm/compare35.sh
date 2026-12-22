#!/usr/bin/env bash
# One Linux runner, one module at a time. Start with a clean checkout and a built Spine.
set -euo pipefail
cd "$(dirname "$0")/../.."
out=.lake/compare35
mkdir -p "$out"
log=$out/timing.tsv
printf 'module\tphase\tseconds\tkib\n' > "$log"
meter() {
  local mod=$1 phase=$2
  shift 2
  /usr/bin/time -f "$mod\t$phase\t%e\t%M" -ao "$log" "$@" > "$out/$mod-$phase.log" 2>&1 || { tail -60 "$out/$mod-$phase.log"; return 1; }
  tail -1 "$log"
}
check() {
  local mod="PrimeComplete.$1"
  meter "$mod" build lake build "+$mod"
  meter "$mod" replay lake env leanchecker -v "$mod"
}
check Mitm.Scan
check Mitm.Block35
check Mitm.Compact35
check Mitm.Hybrid
check Mitm.Hybrid35
check A118478Certificate.ThresholdUniform
check A118478Certificate.Block35Data
for i in {00..31}; do check "A118478Certificate.Block35Chunk$i"; done
check A118478Certificate.Block35Assembly
cat > "$out/Compare.lean" <<'EOF'
import PrimeComplete.A118478Certificate.Block35Assembly
import PrimeComplete.Mitm.Block35
import PrimeComplete.Mitm.Compact35
import PrimeComplete.Mitm.Hybrid35
open PrimeComplete
example : (2 : ℕ)^125 < A118478 35 := A118478Certificate.ThresholdTree.block35_indexed
example : (2 : ℕ)^125 < A118478 35 := Mitm.block35_indexed
example : (2 : ℕ)^125 < A118478 35 := Mitm.Compact.block35_indexed
example : (2 : ℕ)^125 < A118478 35 := Mitm.Hybrid.block35_indexed
#print axioms PrimeComplete.Mitm.Hybrid.block35_indexed
#print axioms PrimeComplete.Mitm.Compact.block35_indexed
#print axioms PrimeComplete.Mitm.block35_indexed
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block35_indexed
EOF
lake env lean "$out/Compare.lean" | tee "$out/axioms.log"
python3 - "$out/axioms.log" <<'PY'
import re,sys
lines=re.findall(r"^'([^']+)' depends on axioms: \[([^\]]+)\]",open(sys.argv[1]).read(),re.M)
if len(lines)!=4 or any({v.strip() for v in a.split(',')}-{'propext','Classical.choice','Quot.sound'} for _,a in lines): sys.exit('axiom check failed')
PY
