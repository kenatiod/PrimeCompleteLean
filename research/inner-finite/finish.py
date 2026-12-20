"""Produce separate kernel proofs by level, split each level by the smallest prime."""
from pathlib import Path
from math import prod
pool=[p for p in range(5,192) if all(p%k for k in range(2,p))]
head="""open PrimeComplete.Track2.InnerCert
set_option maxRecDepth 32768
set_option maxHeartbeats 0"""
for s in range(24,44):
    ps=pool[:s-2]
    R=6*prod(ps)
    with open(f'L{s}.lean','w') as f:
        print('import CensusTree\nimport PrimeComplete.Track2.Level\n'+head,file=f)
        print(f'namespace S{s}',file=f)
        print(f'''def testHead (a : ℕ) (l : List ℕ) : Bool :=
  visit (fun b m => visit (fun c n => visit (fun r o =>
    visit (fun t _ => !(pass5 a b c r t ({R}/(2*r*t))) || probe censusTree (a*b*c*r*t)) o) n) m) l
theorem step {{x : ℕ}} {{xs : List ℕ}} (h : testHead x xs = true) (k : visit testHead xs = true) :
    visit testHead (x::xs) = true := by rw [visit,Bool.and_eq_true]; exact ⟨h,k⟩''',file=f)
        end='(rfl : visit testHead [] = true)'
        for i in reversed(range(len(ps))):
            print(f'theorem h{i} : testHead {ps[i]} {ps[i+1:]} = true := by decide +kernel',file=f)
            end=f'(step h{i} {end})'
        print(f'theorem done : level censusTree {s} = true := by\n  exact {end}\n#print axioms done\nend S{s}',file=f)
with open('All.lean','w') as f:
    print('import Small',file=f)
    for i in range(24,44): print(f'import L{i}',file=f)
    print(head,file=f)
    print('theorem edgeDone : EdgeCheck censusTree := by\n  apply edges_of_levels\n  intro i\n  fin_cases i',file=f)
    for i in range(24,44):print(f'  · exact S{i}.done',file=f)
    print('''theorem completeDone : censusTree.complete := reduce_complete smallDone edgeDone
theorem remainingCheck (ok : censusTree.checked) : RowsCover := IndexTree.cover ok completeDone
#print axioms smallDone
#print axioms edgeDone
#print axioms completeDone
#print axioms remainingCheck''',file=f)
