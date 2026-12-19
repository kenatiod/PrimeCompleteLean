#!/usr/bin/env bash
# Run in the staged package after a successful unmodified Comparator run.
set -euo pipefail
original=$(mktemp)
cp Challenge.lean "$original"
trap 'cp "$original" Challenge.lean; rm -f "$original"' EXIT
python3 - <<'PY'
from pathlib import Path
p = Path("Challenge.lean")
s = p.read_text()
if s.count("(hn : 1 < n)") != 1:
    raise SystemExit("expected one primitive index hypothesis")
p.write_text(s.replace("(hn : 1 < n)", "(hn : 0 < n)"))
PY
# The altered statement itself must compile, and Solution stays unchanged.
lake build Challenge
if bash scripts/verify-comparator.sh > drift.log 2>&1; then
  echo 'Comparator incorrectly accepted a changed primitive index premise'
  exit 1
fi
tail -n 20 drift.log | cut -c 1-300
grep -iE 'mismatch|differ|not (equal|match)|doesn.t match|primitive.*(type|match)|type.*primitive' drift.log | grep -vi 'warning:' | cut -c 1-300 | tail -n 10
