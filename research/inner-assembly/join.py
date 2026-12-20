"""Generate proofs against the single pinned CensusTree. No proof generation is trusted."""
from run import read,sha,audit
from bench import row,emit
from pathlib import Path
import sys,subprocess,hashlib
def combine(xs,op='And.intro'):
    if len(xs)==1:return xs[0]
    m=len(xs)//2
    return f'({op} {combine(xs[:m],op)} {combine(xs[m:],op)})'
common="""open PrimeComplete.Track2.InnerCert
set_option maxHeartbeats 0
set_option maxRecDepth 32768"""
def check(tag,th=None):
    subprocess.run(['bash','../research/inner-finite/verify-one.sh',tag],check=True)
    log=Path(tag+'.log').read_text()
    if th:
        assert f"'{th}' depends on axioms: [propext, Classical.choice, Quot.sound]" in log
    return log
def wrap(name,n):
    w='Wrap'+name
    with open(w+'.lean','w') as f:
        print('import CensusTree\nimport '+name+'\n'+common+'\nnamespace '+w,file=f)
        print(f'theorem same : {name}.support = initial 43 := by decide +kernel',file=f)
        facts=[]
        for i in range(0,n,8):
            tag=name+str(i)
            print(f'theorem b{i} : ∀ d ∈ {name}.rows{tag}.map Row.d, Bounded (initial 43) 25632980991 d := by',file=f)
            print(f'  rw [← same]\n  exact {name}.batch{tag}',file=f)
            facts.append('b'+str(i))
        print(f'theorem ok : IndexTree.checked Tree{name} := by\n  exact '+combine(facts),file=f)
        print('#print axioms ok\nend '+w,file=f)
    check(w,w+'.ok')
def generate(ids):
    sel=[b for b in read() if b[0] in ids]
    assert len(sel)==len(ids)
    with open('input','w') as f:
        for _,_,ds,_,_ in sel:f.writelines(ds)
    with open('input') as f,open('witnesses','w') as out:
        subprocess.run(['./generate'],stdin=f,stdout=out,check=True)
    wit=iter(open('witnesses'))
    for i,name,ds,trials,digest in sel:
        rows=[]
        for line in ds:
            a=list(map(int,next(wit).split()))
            assert a[0]==int(line.split()[0])
            rows.append(row(*a))
        assert sum(r[1] for r in rows)==trials
        emit(name,rows)
        p=Path(name+'.lean')
        code=p.read_text().replace('open PrimeComplete.Track2.InnerCert','namespace '+name+'\nopen PrimeComplete.Track2.InnerCert',1)
        p.write_text(code+'end '+name+'\n')
        assert sha(p)==digest
        audit(name,len(ds),check(name))
        wrap(name,len(ds))
    assert next(wit,None) is None

def join(ids,tag):
    ns=['Inner%05d'%i for i in ids]
    with open(tag+'.lean','w') as f:
        for n in ns:print('import Wrap'+n,file=f)
        print(common,file=f)
        typ=combine(['(IndexTree.checked Tree'+n+')' for n in ns],'And') if len(ids)<725 else 'IndexTree.checked censusTree'
        print(f'theorem verified{tag} : '+typ+' := by\n  exact '+combine(['Wrap'+n+'.ok' for n in ns]),file=f)
        print('#print axioms verified'+tag,file=f)
    check(tag,'verified'+tag)
    sizes=[Path(pre+n+'.olean').stat().st_size for n in ns for pre in ('','Wrap')]
    print('joined',len(ns),'files',len(sizes),'bytes',sum(sizes))
if __name__=='__main__':
    ids=list(map(int,Path('../research/inner-assembly/sample').read_text().split()))
    if sys.argv[1]=='pilot':generate(ids[int(sys.argv[2])::10])
    elif sys.argv[1]=='measure':join(ids,'Pilot')
