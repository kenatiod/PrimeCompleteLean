#!/usr/bin/env bash
# build_A402105.sh: build and axiom-audit the A402105 => A141399 proof locally.
#
# Usage:
#   ./build_A402105.sh /path/to/PrimeCompleteLean
#       Builds and audits the main theorem (A402105.lean). Takes minutes once
#       the Mathlib cache is downloaded.
#
#   From inside a checkout of the track2/a402105 branch:
#       PrimeComplete/OEIS/build_A402105.sh .
#
#   ./build_A402105.sh /path/to/PrimeCompleteLean --kernel /path/to/LC_Solver
#       Also builds the kernel corollary (A402105Kernel.lean). This regenerates
#       and kernel-checks the order 1-13 certificates exactly as CI does, so it
#       can take hours.
#
# Put A402105.lean and A402105Kernel.lean in the same folder as this script.
# If that folder is not the clone's PrimeComplete/OEIS/, the script copies them
# there. It commits nothing.

set -euo pipefail

say()  { printf '\n== %s\n' "$*"; }
fail() { printf '\nFAILED: %s\n' "$*" >&2; exit 1; }

# The LC_Solver commit that CI pins for the order 1-13 certificates.
ARCHIVE_COMMIT=0999c433fbb2649b2b499dc25279eb69cbe5a2f3

[ $# -ge 1 ] || fail "usage: $0 /path/to/PrimeCompleteLean [--kernel /path/to/LC_Solver]"
REPO=$(cd "$1" && pwd) || fail "no such folder: $1"
shift
KERNEL=""
if [ $# -ge 2 ] && [ "$1" = "--kernel" ]; then
  KERNEL=$(cd "$2" && pwd) || fail "no such folder: $2"
fi
HERE=$(cd "$(dirname "$0")" && pwd)

# 1. Check the inputs.
say "Checking files and tools"
for f in A402105.lean A402105Kernel.lean; do
  [ -f "$HERE/$f" ] || fail "$f must sit next to this script in $HERE"
done
[ -f "$REPO/lakefile.lean" ] && [ -d "$REPO/PrimeComplete" ] \
  || fail "$REPO does not look like a PrimeCompleteLean clone"
if ! command -v lake >/dev/null 2>&1; then
  fail "lake not found. Install elan first:
  curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
then open a new terminal and rerun this script."
fi
cd "$REPO"
echo "repo:      $REPO ($(git rev-parse --short HEAD 2>/dev/null || echo 'not a git checkout'))"
echo "toolchain: $(cat lean-toolchain)"

# 2. Copy the proof files into the library, unless the script is already
#    running from that folder (as it does inside the repository).
if [ "$HERE" = "$REPO/PrimeComplete/OEIS" ]; then
  say "Proof files already in place in PrimeComplete/OEIS/"
else
  say "Copying proof files into PrimeComplete/OEIS/"
  cp "$HERE/A402105.lean"       PrimeComplete/OEIS/A402105.lean
  cp "$HERE/A402105Kernel.lean" PrimeComplete/OEIS/A402105Kernel.lean
fi

# 3. Fetch prebuilt Mathlib. Without the cache, Mathlib builds from source for hours.
say "Fetching the Mathlib cache (the first run downloads a few GB)"
lake exe cache get

# 4. Build the main theorem.
mkdir -p build-A402105
say "Building PrimeComplete.OEIS.A402105"
lake build +PrimeComplete.OEIS.A402105 2>&1 | tee build-A402105/build.log

# 5. Audit the axioms. Only propext, Classical.choice and Quot.sound may appear.
audit() {  # $1 = audit file, $2 = log
  lake env lean "$1" 2>&1 | tee "$2"
  if grep -Eq 'sorryAx|ofReduceBool|_native|error' "$2"; then
    fail "nonstandard axiom or error in $2"
  fi
  local extra
  # One token per line; drop blanks first (BSD grep rejects an empty alternative).
  extra=$(grep -Eo 'axioms: \[[^]]*\]' "$2" | tr -d '[],' | tr ' ' '\n' \
    | sed '/^$/d' | grep -Ev '^(axioms:|propext|Classical\.choice|Quot\.sound)$' || true)
  [ -z "$extra" ] || fail "unexpected axioms: $extra"
  grep -q 'depends on axioms' "$2" || fail "no axiom report in $2"
}

say "Axiom audit of the main theorem"
cat > build-A402105/A402105Audit.lean <<'EOF'
import PrimeComplete.OEIS.A402105
#print axioms PrimeComplete.primorial_le_of_le
#print axioms PrimeComplete.exists_primorial_interval
#print axioms PrimeComplete.A402105_le_of_primeComplete
#print axioms PrimeComplete.OEIS.orderExcluded_of_A402105
#print axioms PrimeComplete.OEIS.A141399_eq_catalogue_of_A402105
EOF
audit build-A402105/A402105Audit.lean build-A402105/axioms.log
say "PASS: main theorem builds and uses only the standard axioms"

# 6. Optionally, the kernel corollary.
if [ -n "$KERNEL" ]; then
  say "Kernel corollary: checking the LC_Solver archive"
  [ -d "$KERNEL/Certificates_v7" ] || fail "$KERNEL/Certificates_v7 not found"
  have=$(git -C "$KERNEL" rev-parse HEAD)
  [ "$have" = "$ARCHIVE_COMMIT" ] \
    || fail "LC_Solver is at $have; CI pins $ARCHIVE_COMMIT. Run: git -C $KERNEL checkout $ARCHIVE_COMMIT"

  # The importer refuses to overwrite, so reuse earlier generated sources.
  if [ -d PrimeComplete/Certificates/Generated/Through13 ]; then
    echo "Through13 already generated; reusing it"
  else
    python3 scripts/import_pell_certificates.py --archive "$KERNEL/Certificates_v7" \
      --max-order 13 --kernel-only
  fi
  if [ -d PrimeComplete/Track0/SieveGenerated ]; then
    echo "SieveGenerated already present; reusing it"
  else
    python3 scripts/generate_kernel_sieve.py
  fi
  python3 scripts/validate_generated_sources.py \
    PrimeComplete/Certificates/Generated/Through13 PrimeComplete/Track0/SieveGenerated

  say "Building PrimeComplete.OEIS.A402105Kernel (long)"
  lake build +PrimeComplete.OEIS.A402105Kernel 2>&1 | tee build-A402105/kernel-build.log

  say "Axiom audit of the kernel corollary"
  cat > build-A402105/A402105KernelAudit.lean <<'EOF'
import PrimeComplete.OEIS.A402105Kernel
#print axioms PrimeComplete.OEIS.A141399_greatest_of_A402105
#print axioms PrimeComplete.OEIS.A141399_card_of_A402105
EOF
  audit build-A402105/A402105KernelAudit.lean build-A402105/kernel-axioms.log
  say "PASS: kernel corollary builds and uses only the standard axioms"
fi

say "Done. Logs are in $REPO/build-A402105/"
git status --short 2>/dev/null || true
