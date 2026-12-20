import PrimeComplete.Track2.EdgeSplit
import PrimeComplete.Track2.TargetIndex

namespace PrimeComplete.Track2.InnerCert
open Finset

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def pool : List ℕ := primes191.drop 2

theorem ordered_support (E : Finset ℕ) (h : E ⊆ initial 43) (hi : ∀ p ∈ E, 3 < p) :
    ∃ l : List ℕ, l.Sublist pool ∧ l.Pairwise (· < ·) ∧ l.toFinset = E ∧
      l.length = E.card ∧ l.prod = ∏ p ∈ E, p := by
  have hp : pool.Pairwise (· < ·) := by decide +kernel
  have he : ∀ p ∈ initial 43, 3 < p → p ∈ pool := by decide +kernel
  let l := pool.filter (fun p => decide (p ∈ E))
  have sub : l.Sublist pool := List.filter_sublist
  have so : l.Pairwise (· < ·) := hp.sublist sub
  have nd := so.imp (fun h => ne_of_lt h)
  have hn : l.Nodup := nd
  have eq : l.toFinset = E := by
    ext p
    simp only [l,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun hm => ⟨he p (h hm) (hi p hm),hm⟩⟩
  refine ⟨l,sub,so,eq,?_,?_⟩
  · rw [← eq,List.toFinset_card_of_nodup hn]
  · rw [← eq,List.prod_toFinset _ hn]
    simp

theorem edge_quotient {S : Finset ℕ} {a b c r t : ℕ} (h2 : 2 ∈ S)
    (h : ({a,b,c,r,t} : Finset ℕ) ⊆ S) (ha : 3 < a)
    (hs : [a,b,c,r,t].Pairwise (· < ·)) :
    (∏ p ∈ S, p) / (2*r*t) = a*b*c*omittedProduct S {a,b,c,r,t} := by
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq,List.pairwise_nil] at hs
  have sub : insert 2 ({a,b,c,r,t} : Finset ℕ) ⊆ S := insert_subset h2 h
  have hp := prod_sdiff sub (f := fun p => p)
  have eq : (∏ p ∈ S, p) = 2*r*t*(a*b*c*omittedProduct S {a,b,c,r,t}) := by
    unfold omittedProduct
    rw [← hp]
    simp only [prod_insert (by simp <;> omega : 2 ∉ ({a,b,c,r,t} : Finset ℕ)),
      prod_insert (by simp <;> omega : a ∉ ({b,c,r,t} : Finset ℕ)),
      prod_insert (by simp <;> omega : b ∉ ({c,r,t} : Finset ℕ)),
      prod_insert (by simp <;> omega : c ∉ ({r,t} : Finset ℕ)),
      prod_insert (by simp <;> omega : r ∉ ({t} : Finset ℕ)),prod_singleton]
    ring
  have hr : 0 < r := by omega
  have ht : 0 < t := by omega
  rw [eq,Nat.mul_div_cancel_left _ (by positivity)]

def probe (tree : IndexTree) (n : ℕ) : Bool :=
  (n == 1 || tree.hit n) && tree.hit (2*n) && tree.hit (3*n) && tree.hit (6*n)

theorem probe_sound {tree : IndexTree} {E U : Finset ℕ} (hi : ∀ p ∈ E, 3 < p)
    (hu : U ⊆ {2,3}) (h : 1 < ∏ p ∈ U ∪ E, p) (ok : probe tree (∏ p ∈ E, p) = true) :
    tree.hit (∏ p ∈ U ∪ E, p) = true := by
  have dis : Disjoint U E := by
    apply disjoint_left.mpr
    intro p hp he
    have := hu hp
    simp at this
    have := hi p he
    omega
  have f : (∏ p ∈ U, p) ∈ ([1,2,3,6] : List ℕ) := by
    have tab : ∀ V ∈ ({2,3} : Finset ℕ).powerset, (∏ p ∈ V, p) ∈ ([1,2,3,6] : List ℕ) := by
      decide +kernel
    exact tab U (mem_powerset.mpr hu)
  rw [prod_union dis] at h ⊢
  simp only [probe,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  simp only [List.mem_cons,List.not_mem_nil,or_false] at f
  rcases f with e|e|e|e <;> rw [e] at h ⊢
  · rw [one_mul] at h ⊢
    exact ok.1.1.1.resolve_left (ne_of_gt h)
  · exact ok.1.1.2
  · exact ok.1.2
  · exact ok.2

#check List.mem_sublistsLen
#print axioms ordered_support
#print axioms edge_quotient
#print axioms probe_sound
end PrimeComplete.Track2.InnerCert
