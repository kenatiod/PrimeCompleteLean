import PrimeComplete.Track2.Enumeration

namespace PrimeComplete.Track2.InnerCert
open Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def signs (a b c r t B : ℕ) : Prop :=
    B%8 = (5*(a*b*c))%8 ∧
    jacobiSym (-3 * ((B/a:ℕ):ℤ)) a = jacobiSym ((b*c:ℕ):ℤ) a ∧
    jacobiSym (-3 * ((B/b:ℕ):ℤ)) b = jacobiSym ((a*c:ℕ):ℤ) b ∧
    jacobiSym (-3 * ((B/c:ℕ):ℤ)) c = jacobiSym ((a*b:ℕ):ℤ) c ∧
    jacobiSym (-3 * (B:ℤ)) r = jacobiSym ((a*b*c:ℕ):ℤ) r ∧
    jacobiSym (-3 * (B:ℤ)) t = jacobiSym ((a*b*c:ℕ):ℤ) t

def SmallCheck (tree : IndexTree) : Prop :=
  ∀ n : ℕ, n ≤ 4 → ∀ l ∈ pool.sublistsLen n, probe tree l.prod = true

def EdgeCheck (tree : IndexTree) : Prop :=
  ∀ s : ℕ, 24 ≤ s → s ≤ 43 → ∀ a b c r t : ℕ,
    [a,b,c,r,t] ∈ pool.sublistsLen 5 → t ∈ initial s →
    signs a b c r t ((∏ p ∈ initial s, p) / (2*r*t)) →
    probe tree (a*b*c*r*t) = true

theorem reduce_complete {tree : IndexTree} (small : SmallCheck tree) (edge : EdgeCheck tree) :
    tree.complete := by
  intro E he U hu h
  obtain ⟨hi,hcases⟩ := he
  apply probe_sound hi hu h
  have sub : E ⊆ initial 43 := by
    rcases hcases with h4|⟨_,s,hs,ht,hsu,_⟩
    · exact h4.1
    · exact Subset.trans hsu (support_sizes s hs ht).2.2.1
  obtain ⟨l,hl,hord,eq,len,pr⟩ := ordered_support E sub hi
  rw [← pr]
  rcases hcases with h4|⟨h5,s,hs,ht,hsu,h8,hχ⟩
  · exact small E.card h4.2 l (List.mem_sublistsLen.mpr ⟨hl,len⟩)
  · rw [h5] at len
    have hm : l ∈ pool.sublistsLen 5 := List.mem_sublistsLen.mpr ⟨hl,len⟩
    rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨r,_|⟨t,_|⟨x,xs⟩⟩⟩⟩⟩⟩ <;> simp at len
    change ({a,b,c,r,t} : Finset ℕ) = E at eq
    subst E
    have H := support_sizes s hs ht
    have hp : ∀ p ∈ initial 43, Nat.Prime p := by decide +kernel
    have heq := edge_quotient H.1 hsu (hi a (by simp)) hord
    have hh := split_test (fun p h => hp p (H.2.2.1 h)) hχ h8 heq
    simpa only [List.prod_cons,List.prod_nil,mul_one,mul_assoc] using
      edge s hs ht a b c r t hm (hsu (by simp)) hh

theorem rows_of_checks {tree : IndexTree} (ok : tree.checked)
    (small : SmallCheck tree) (edge : EdgeCheck tree) : RowsCover :=
  IndexTree.cover ok (reduce_complete small edge)

#print axioms reduce_complete
#print axioms rows_of_checks
end PrimeComplete.Track2.InnerCert
