set -euo pipefail
src=../research/inner-cert
cost=../research/cubic-cost
test -e /usr/include/gmpxx.h || (sudo apt-get update -qq && sudo apt-get install -y libgmp-dev)
g++ -O3 "$cost/edge.cpp" -o edge
g++ -O3 -fopenmp "$cost/cost.cpp" -lgmpxx -lgmp -o cost
./edge >sets
./cost sample <sets | sort -n >sample
grep -E '  (sample|sets)$' "$cost/data.sha256" | sha256sum -c
python3 "$src/bench.py"
cat >AuditInner.lean <<'LEAN'
import PrimeComplete.Track2.InnerBlock
open PrimeComplete.Track2.InnerCert
#print axioms walk_sound
#print axioms kept
#print axioms sound
#print axioms pass_sound
#print axioms scan_sound
#print axioms ceiling
#print axioms block_ceiling
LEAN
lake env lean AuditInner.lean | tee audit-inner.log
for name in walk_sound kept sound pass_sound scan_sound ceiling block_ceiling; do
  grep -E "^'PrimeComplete.Track2.InnerCert.$name' (does not depend on any axioms|depends on axioms: \\[(propext|Quot.sound|Classical.choice)(, (propext|Quot.sound|Classical.choice))*\\])$" audit-inner.log
done
for name in BigUnit Powers Typical ManyDivisors; do
  /usr/bin/time -f "$name elapsed=%e RSS_KiB=%M" lake env lean "$name.lean" | tee "$name.log"
  test "$(grep -Ec "^'batch[A-Za-z0-9]+' (does not depend on any axioms|depends on axioms: \\[(propext|Quot.sound|Classical.choice)(, (propext|Quot.sound|Classical.choice))*\\])$" "$name.log")" = "$(grep -c '^theorem batch' "$name.lean")"
done
cat >Controls.lean <<'LEAN'
import PrimeComplete.Track2.InnerBlock
open PrimeComplete.Track2.InnerCert
-- The small witness 3 + 2√2 needs ordinate 2.
example : check ⟨2,3,2,2,[2],2,[2]⟩ = true := by decide +kernel
example : check ⟨2,3,2,2,[2],2,[]⟩ = false := by decide +kernel
example : check ⟨2,3,2,1,[],1,[1]⟩ = false := by decide +kernel
example : check ⟨2,5,2,2,[2],2,[2]⟩ = false := by decide +kernel
-- Even X = 2 is not an odd-coordinate base. X = 7 must be retained.
example : check ⟨3,7,4,4,[2,2],6,[4]⟩ = true := by decide +kernel
example : check ⟨3,7,4,4,[2,2],6,[1]⟩ = false := by decide +kernel
-- A nonminimal witness must retain the lower base as well.
example : check ⟨2,17,12,12,[2,2,3],16,[2,12]⟩ = true := by decide +kernel
example : check ⟨2,17,12,12,[2,2,3],16,[12]⟩ = false := by decide +kernel
LEAN
lake env lean Controls.lean
