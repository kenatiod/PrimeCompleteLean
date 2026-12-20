from targets import *
def pack(items):
    if len(items)==1:return items[0][1]
    mid=len(items)//2
    return [items[mid-1][0]]+pack(items[:mid])+pack(items[mid:])
def lit(ds):return '"'+' '.join(map(str,ds))+'"'
with open('CensusTree.lean','w') as f:
    print("""import Lean
import PrimeComplete.Track2.Scan
open PrimeComplete.Track2.InnerCert
open Lean
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def makeLeaf (ds : List Nat) : Expr :=
  let nil := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat)
  mkApp (mkConst ``IndexTree.leaf) (ds.foldr (fun d z =>
    mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) (mkRawNatLit d) z) nil)
def makeTree : Nat → List Nat → Expr × List Nat
  | 0, ns => (makeLeaf [],ns)
  | _+1, [] => (makeLeaf [],[])
  | j+1, v::vs =>
    if v = 0 then (makeLeaf (vs.take 8),vs.drop 8)
    else
      let (l,ls) := makeTree j vs
      let (r,rs) := makeTree j ls
      (mkApp3 (mkConst ``IndexTree.fork) (mkRawNatLit v) l r,rs)
elab "packedTree " data:str : term => do
  let str := data.getString
  let (e,rest) := makeTree 16 ((str.splitOn " ").map String.toNat!)
  unless rest.isEmpty do throwError "unused input"
  return e
""",file=f)
    offset=0
    for (hi,tag),entry in zip(nodes,modules):
        n=int(entry.split()[3])
        ls=[(target[offset+j+len(v)-1],[0]+v) for j in range(0,n,8) for v in [target[offset+j:offset+min(j+8,n)]]]
        offset+=n
        print('noncomputable def '+tag+' : IndexTree := packedTree '+lit(pack(ls)),file=f)
    print('noncomputable def censusTree : IndexTree := '+tree(nodes),file=f)
with open('Small.lean','w') as f:
    print('import CensusTree\n'+head,file=f)
    print("""theorem glue {x : ℕ} {xs : List ℕ} (h : subsetScan censusTree 3 x xs = true)
    (k : subsetScan censusTree 4 1 xs = true) : subsetScan censusTree 4 1 (x::xs) = true := by
  rw [subsetScan, Bool.and_eq_true,one_mul]
  exact ⟨h,k⟩""",file=f)
    end='(by decide +kernel : subsetScan censusTree 4 1 [] = true)'
    for i in reversed(range(len(pool))):
        print(f'theorem part{i} : subsetScan censusTree 3 {pool[i]} {pool[i+1:]} = true := by decide +kernel',file=f)
        print("""theorem glue {x : ℕ} {xs : List ℕ} (h : subsetScan censusTree 3 x xs = true)
    (k : subsetScan censusTree 4 1 xs = true) : subsetScan censusTree 4 1 (x::xs) = true := by
  rw [subsetScan, Bool.and_eq_true,one_mul]
  exact ⟨h,k⟩""",file=f)
    end=f'(glue part{i} {end})'
    print('theorem smallDone : SmallCheck censusTree := small_of_scan '+end+'\n#print axioms smallDone',file=f)
