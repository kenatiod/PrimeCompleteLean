"""Emit checked Lean rows. The generator never asserts minimality of the witness."""
import sys
from math import isqrt,prod
from collections import Counter
if hasattr(sys,'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)
primes = [i for i in range(2,192) if all(i%j for j in range(2,i))]
def row(d,x,y,B,*_):
    n=B
    fs=[]
    for p in primes:
        while n%p==0:
            n//=p
            fs.append(p)
    assert n==1 and B>0 and y%B==0
    # Large multiplicities first, to limit redundant recursion.
    counts=Counter(fs)
    fs.sort(key=lambda p:(counts[p],p),reverse=True)
    hint=isqrt(d*B*B)
    keep=[]
    zs=[1]
    for p,e in counts.items():
        zs=[a*p**i for a in zs for i in range(e+1)]
    for z in zs:
        N=d*z*z+1
        t=hint*z//B
        if not t*t<N<(t+1)**2:
            assert isqrt(N)**2==N
            if N%2:keep.append(z)
    return f'⟨{d},{x},{y},{B},{fs},{hint},{keep}⟩',len(zs),len(keep)
def emit(name,rows):
    with open(name+'.lean','w') as f:
        print('''import PrimeComplete.Track2.InnerBlock
open PrimeComplete.Track2.InnerCert
set_option maxRecDepth 16000
set_option maxHeartbeats 0
''',file=f)
        print("def support : Finset ℕ := {"+','.join(map(str,primes))+"}",file=f)
        print("theorem small2 : 2 ∈ support := by decide +kernel",file=f)
        print("theorem primes : ∀ p ∈ support, Nat.Prime p := by decide +kernel",file=f)
        print("theorem cutoff : ∀ p ∈ support, p ≤ 191 := by decide +kernel",file=f)
        for i in range(0,len(rows),8):
            tag=name+str(i)
            print('def rows'+tag+' : List Row := ['+',\n'.join(r[0] for r in rows[i:i+8])+']',file=f)
            print(f'theorem batch{tag} : ∀ d ∈ rows{tag}.map Row.d, Bounded support 25632980991 d := by\n  refine block_ceiling small2 primes cutoff ?_\n  decide +kernel',file=f)
            print(f'#print axioms batch{tag}',file=f)
    print(name,len(rows),sum(r[1] for r in rows),sum(r[2] for r in rows))
if __name__=='__main__':
    rows={}
    for line in open('sample'):
        d,*r=map(int,line.split())
        rows[d]=row(d,*r)
    assert len(rows)==256
    emit('BigUnit',[rows.pop(87694492579)])
    emit('ManyDivisors',[rows.pop(1288433077)])
    emit('Typical',list(rows.values()))
    with open("Powers.lean","w") as f:
        print("""import PrimeComplete.Track2.InnerPowers
open PrimeComplete.Track2.InnerCert
set_option maxRecDepth 16000
set_option maxHeartbeats 0""",file=f)
        print("def support : Finset ℕ := {"+','.join(map(str,primes))+"}",file=f)
        print("theorem batchPowers : (",file=f)
        print(" &&\n".join(f"powers support 25632980991 {d} {y}" for d,x,y,B,*_ in
              (map(int,line.split()) for line in open('sample')) if y==B),file=f)
        print(") = true := by decide +kernel\n#print axioms batchPowers",file=f)
