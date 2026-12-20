set -euo pipefail
export LEAN_PATH="${LEAN_PATH}:."
run() {
  /usr/bin/time -f "$1 time=%e RSS_KiB=%M" lean -j1 -o "$1.olean" "$1.lean" >"$1.log" 2>&1 || { tail -c 3500 "$1.log"; exit 1; }
  tail -n 2 "$1.log"
  if grep -E 'sorryAx|warning:|error:' "$1.log"; then exit 1; fi
  du -h "$1.olean"
}
for i in Inner00000 Inner00551; do
  run "Targets$i"
  run "$i"
  run "Wrap$i"
  grep -Fx "'Wrap$i.covered' depends on axioms: [propext, Classical.choice, Quot.sound]" "Wrap$i.log"
done
run Join
grep -Fx "'joined' depends on axioms: [propext, Classical.choice, Quot.sound]" Join.log
run Lookup
for decl in pilot_hit pilot_hit_large; do
  grep -Fx "'$decl' depends on axioms: [propext, Classical.choice, Quot.sound]" Lookup.log
done
