"""Generate contiguous Lean kernel checks. Run in R13Wall via python3 ../scale.py"""
from bands import *
from pathlib import Path
def emit(b,start,n,chunk=128):
    ps=P[b-1::-1]
    q=prod(ps)
    assert 1<=start<start+n<=2**b
    target=f"B{b}_{start}_{n}"
    stats=Counter()
    with open(target+'.lean','w') as f:
        def line(s):print(s,file=f)
        line(f'module\npublic import Mask\n@[expose] public section\nopen R13Wall\nnamespace {target}\nset_option maxRecDepth 16384\nset_option maxHeartbeats 0')
        line(f'def primes : List ℕ := {ps}')
        line(f'def power : ℕ := {q}^160')
        line(f'theorem product_check : primes.prod = {q} := by decide +kernel')
        def region(i,j):return f'Region primes power {2*L[b]} {H} {i} {j}'
        def emit_range(i,length):
            j=i+length
            name=f'check_{i}_{j}'
            if length>chunk:
                k=max(1,length//chunk//2)*chunk
                x=emit_range(i,k)
                y=emit_range(i+k,length-k)
                line(f'theorem {name} : {region(i,j)} := joinRegions {x} {y}')
                return name
            entries=[]
            for mask in range(i,j):
                d=prod(p for k,p in enumerate(ps) if mask>>k&1)
                kind,c,_=make(d,b,list(cf(d)))
                tag='band'
                if not c:tag='farey'; c=farey(d,b)
                stats[tag]+=1
                stats['steps']+=len(c)
                literal='.'+tag+' ['+','.join('⟨%d,%d,%d,%d⟩'%s for s in c)+']'
                if tag=='farey':
                    line(f'def fallback{mask} : Evidence := '+literal)
                    literal=f'fallback{mask}'
                entries.append(literal)
            line(f'def data{i} : List Evidence := ['+',\n'.join(entries)+']')
            line(f'theorem {name} : {region(i,j)} := scan_sound data{i} (by decide +kernel)')
            return name
        root=emit_range(start,n)
        line('#print axioms '+root)
        line('end '+target)
    print(target,stats,flush=True)
def build(b,width,chunk):
    count=2**b
    parts=[]
    for start in range(1,count,width):
        n=min(width,count-start)
        emit(b,start,n,chunk)
        parts.append((f'B{b}_{start}_{n}',start,start+n))
    def tree(seq):
        if len(seq)==1:
            name,i,j=seq[0]
            return f'{name}.check_{i}_{j}'
        k=len(seq)//2
        return f'(joinRegions {tree(seq[:k])} {tree(seq[k:])})'
    with open(f'Cap{b}.lean','w') as f:
        print('module\npublic import Constants',file=f)
        for p,i,j in parts:print('public import '+p,file=f)
        print('@[expose] public section\nopen R13Wall',file=f)
        print(f'theorem cap{b} : SmoothCap {b} {L[b]} := from{b} {tree(parts)}',file=f)
        print(f'#print axioms cap{b}',file=f)
if __name__=='__main__':build(*map(int,sys.argv[1:]))
