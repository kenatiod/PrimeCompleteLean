#!/usr/bin/env bash
set -euo pipefail
lake build PrimeComplete.Track2.Catalogue
python3 audit.py > Audit.lean
lake env lean Audit.lean | tee audit.log
python3 audit.py audit.log
