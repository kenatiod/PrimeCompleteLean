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

g=[]
for d in kernels(21):
    if d==1 or d>64:continue
    c=farey(d,21)
    g.append((d,c))
    if len(g)==N:break
assert len(g)==N
print("farey",len(g),sum(len(c) for _,c in g))
# Separate declarations avoid deep reduction of the outer list.
with open('farey.lean','w') as f:
    print('import Solution\nopen R13Wall\nset_option maxHeartbeats 0\nset_option maxRecDepth 16384',file=f)
    for i,(d,c) in enumerate(g):
        row=','.join('⟨%d,%d,%d,%d⟩'%s for s in c)
        print(f'def r{i} : List Bracket := [{row}]',file=f)
        print(f'theorem checked{i} : brackets {d} ({prod(P)}^160) {2*L[21]} {H} 1 r{i} = true := by decide +kernel',file=f)
    print('#print axioms checked31',file=f)
