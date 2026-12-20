"""Generate witness-free Lean interfaces without altering the replay modules."""
import hashlib
from pathlib import Path
import sys
from bench import emit,row

root=Path(sys.argv[1])
manifest=(root/'manifest').read_bytes()
assert hashlib.sha256(manifest).hexdigest()=='7167e9b5eed85327d576302c0165863a101281dd44030b964396b95dee44241f'
entries=manifest.decode().splitlines()
K=25632980991
common="""open PrimeComplete.Track2.InnerCert
set_option maxRecDepth 16000
set_option maxHeartbeats 0
"""
def tree(items,op):
    if len(items)==1:return items[0]
    m=len(items)//2
    return op(tree(items[:m],op),tree(items[m:],op))
def generate(i,data):
    name,lo,hi,count,leaves,_,digest=entries[i].split()
    ds=[r[0] for r in data]
    assert len(ds)==int(count) and ds[0]==int(lo) and ds[-1]==int(hi)
    rows=[row(*a) for a in data]
    assert sum(a[1] for a in rows)==int(leaves)
    emit(name,rows)
    path=Path(name+'.lean')
    code=path.read_text().replace('open PrimeComplete.Track2.InnerCert',
        'namespace '+name+'\nopen PrimeComplete.Track2.InnerCert',1)
    path.write_text(code+'end '+name+'\n')
    assert hashlib.sha256(path.read_bytes()).hexdigest()==digest
    target='Targets'+name
    Path(target+'.lean').write_text('import PrimeComplete.Track2.SixSelection\n'+common+
        f'def {target} : List ℕ := {ds}\n')
    tag='Wrap'+name
    with open(tag+'.lean','w') as f:
        print('import '+target+'\nimport '+name+'\n'+common,file=f)
        print(f'namespace {tag}',file=f)
        print(f'theorem same : {name}.support = initial 43 := by decide +kernel',file=f)
        print(f'def good (xs : List ℕ) := ∀ d ∈ xs, Bounded (initial 43) {K} d',file=f)
        print("""theorem combine {a b : List ℕ} (ha : good a) (hb : good b) : good (a ++ b) := by
  intro d hd
  rcases List.mem_append.mp hd with h | h
  · exact ha d h
  · exact hb d h""",file=f)
        facts=[]
        for j in range(0,len(ds),8):
            label=name+str(j)
            print(f'theorem part{j} : good {ds[j:j+8]} := by',file=f)
            print(f'  unfold good\n  rw [← same]\n  exact {name}.batch{label}',file=f)
            facts.append('part'+str(j))
        print(f'theorem covered : ∀ d ∈ {target}, Bounded (initial 43) {K} d := by',file=f)
        print('  exact '+tree(facts,lambda a,b:f'(combine {a} {b})'),file=f)
        print('#print axioms covered\nend '+tag,file=f)
    return name

data=iter([tuple(map(int,line.split())) for line in open('witnesses')])
names=[generate(int(i),[next(data) for _ in range(int(entries[int(i)].split()[3]))]) for i in sys.argv[2:]]
assert next(data,None)==None
with open('Join.lean','w') as f:
    for name in names:print('import Wrap'+name,file=f)
    print(common,file=f)
    print(f'theorem joined : ∀ ds ∈ {[("Targets"+name) for name in names]!s}, ∀ d ∈ ds, Bounded (initial 43) {K} d := by'.replace("'",""),file=f)
    print('  intro ds hd\n  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd',file=f)
    print('  rcases hd with '+' | '.join(['rfl']*len(names)),file=f)
    for name in names:print('  · exact Wrap'+name+'.covered',file=f)
    print('#print axioms joined',file=f)
if names==['Inner00000','Inner00551']:
    with open('Lookup.lean','w') as f:
        print("""import Join
import PrimeComplete.Track2.TargetIndex
open PrimeComplete.Track2.InnerCert
open PrimeComplete.Track2.InnerCert.IndexTree
set_option maxRecDepth 16000
set_option maxHeartbeats 0
def pilot : IndexTree := .fork 3486 (.leaf TargetsInner00000) (.leaf TargetsInner00551)
theorem pilot_checked : IndexTree.checked pilot :=
  by exact And.intro WrapInner00000.covered WrapInner00551.covered
theorem pilot_hit : Bounded (initial 43) 25632980991 3486 :=
  IndexTree.sound pilot_checked (by decide +kernel)
theorem pilot_hit_large : Bounded (initial 43) 25632980991 1288433077 :=
  IndexTree.sound pilot_checked (by decide +kernel)
example : hit 1 pilot = false := by decide +kernel
#print axioms pilot_hit
#print axioms pilot_hit_large""",file=f)
