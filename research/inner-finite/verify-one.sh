set -euo pipefail
echo "Checking $1"
if ! /usr/bin/time -f "$1 seconds=%e RSS_KiB=%M" lean -j1 -DmaxErrors=3 -o "$1.olean" "$1.lean" >"$1.log" 2>&1; then
  head -40 "$1.log" | cut -c1-300
  exit 255
fi
tail -6 "$1.log"
if grep -E 'sorryAx|native_decide|error:' "$1.log"; then exit 255; fi
