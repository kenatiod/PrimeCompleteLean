"""Generate four deterministic kernel benchmarks from the high band."""
from bands import *
from pathlib import Path
N=32
groups={k:[] for k in ('single','chain','gap','real')}
for d in kernels(21):
    if d==1:continue
    k,c,pts=make(d,21,list(cf(d)))
    if c and len(groups[k])<N:
        groups[k].append((d,c))
    if all(len(g)==N for g in groups.values()):break
for k,g in groups.items():
    assert len(g)==N
    print(k,len(g),sum(len(c) for _,c in g))
    rows=',\n'.join('('+str(d)+',['+','.join('⟨%d,%d,%d,%d⟩'%s for s in c)+'])' for d,c in g)
    Path(k+'.lean').write_text(f'''import Solution
open R13Wall
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def rows : List (ℕ × List Step) := [
{rows}]
theorem checked : batch ({prod(P)}^160) {H} {2*L[21]} rows = true := by decide +kernel
#print axioms checked
''')
