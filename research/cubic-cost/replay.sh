#!/bin/bash
set -euo pipefail
export LC_ALL=C
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-4}
g++ -O3 edge.cpp -o edge
g++ -O3 -fopenmp cost.cpp -lgmpxx -lgmp -o cost
./edge >sets
./cost <sets | sort -n >newrows
./cost sample <sets | sort -n >sample
sha256sum -c data.sha256
python3 summary.py
python3 pilot.py >Pilot.lean
lean --version
/usr/bin/time -v lean Pilot.lean | tee pilot.log
test "$(grep -cE "^'CostPilot.chunk[0-9]+' (does not depend on any axioms|depends on axioms: \\[(propext|Quot.sound|Classical.choice)(, (propext|Quot.sound|Classical.choice))*\\])$" pilot.log)" = 16
python3 from_caps.py
sha256sum -c recovered.sha256
python3 eligible.py
python3 constants.py
