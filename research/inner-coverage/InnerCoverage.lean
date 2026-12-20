import PrimeComplete.Track2.InnerBlock
import PrimeComplete.Track2.CubicSqueeze

/-! Symbolic coverage of all six-omission cases. The finite table of
Bounded statements is a premise here, not an axiom. -/
namespace PrimeComplete.Track2.InnerCert
open Finset Cubic
variable {S T : Finset ℕ} {D d k : ℕ} {e : ℤ}

def high (d : ℕ) := d.primeFactors.filter fun p => 3 < p

/-- The fifth prime is subject to the mod-eight and character tests only
when all five survive in the squarefree part. -/
def Admissible (S : Finset ℕ) (d : ℕ) : Prop :=
  1 < d ∧ Squarefree d ∧ d.primeFactors ⊆ S ∧
    ((high d).card ≤ 4 ∨ ((high d).card = 5 ∧
      ∃ D : ℕ, D % 8 = 5 ∧ D.primeFactors ⊆ S ∧ Squarefree D ∧
        S \ D.primeFactors = insert 2 (high d) ∧ high d ⊆ eligible (D:ℤ) S))

theorem mod_eight (hk : 0 < k) (he : (normFactor k:ℤ) = (D:ℤ)*e^2) :
    D % 8 = 5 := by
  obtain ⟨t,ht⟩ := Nat.two_dvd_mul_add_one k
  have hp : 0 < k*(k+1) := by positivity
  have hn : (normFactor k:ℤ) % 8 = 5 := by unfold normFactor; omega
  rw [he,pow_two,Int.mul_emod,Int.mul_emod e e] at hn
  have table : ∀ a b : Fin 8,
      ((a.val:ℤ) * (((b.val:ℤ)*b.val)%8))%8 = 5 → a.val = 5 := by decide +kernel
  have hh := table ⟨D%8,by omega⟩ ⟨(e%8).toNat,by omega⟩
  apply hh
  change ((↑(D%8):ℤ)*((↑(e%8).toNat*(↑(e%8).toNat:ℤ))%8))%8 = 5
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ e%8)]
  exact_mod_cast hn

theorem inner_parameter (h2 : 2 ∈ S) (hsq : Squarefree D) (hd : D.primeFactors ⊆ S)
    (hj : (S \ D.primeFactors).card ≤ 6) (hk : 0 < k)
    (hs : (k*(k+1)).primeFactors ⊆ S) (he : (normFactor k:ℤ) = (D:ℤ)*e^2) :
    (high (k*(k+1))).card ≤ 5 ∧ ∃ d z : ℕ, Admissible S d ∧ k*(k+1) = d*z^2 := by
  have h8 := mod_eight hk he
  have h0 : 2 ∉ D.primeFactors := by
    intro h
    have := (Nat.mem_primeFactors.mp h).2.1
    omega
  have hE : high (k*(k+1)) ⊆ eligible (D:ℤ) S := by
    intro p h
    obtain ⟨h1,h2'⟩ := mem_filter.mp h
    exact (inner_eligible hk he hs h1 h2').1
  have sub : insert 2 (high (k*(k+1))) ⊆ S \ D.primeFactors := by
    intro p h
    rcases mem_insert.mp h with rfl|ht
    · exact mem_sdiff.mpr ⟨h2,h0⟩
    obtain ⟨hp,_,hn,_⟩ := mem_filter.mp (hE ht)
    refine mem_sdiff.mpr ⟨hp,fun h => hn ?_⟩
    exact_mod_cast (Nat.mem_primeFactors.mp h).2.1
  have sz := (card_le_card sub).trans hj
  rw [card_insert_of_notMem (by simp [high])] at sz
  refine ⟨by omega,?_⟩
  obtain ⟨d,z,hp,_,hz,hsf⟩ := Nat.sq_mul_squarefree_of_pos
    (show 0 < k*(k+1) by positivity)
  have hn : k*(k+1) = d*z^2 := by rw [← hz]; ring
  have h1 : 1 < d := by
    by_contra! hh
    rw [show d = 1 by omega,one_mul] at hn
    by_cases hl : z ≤ k
    · nlinarith
    · have : k+1 ≤ z := by omega
      nlinarith
  have sub' : d.primeFactors ⊆ (k*(k+1)).primeFactors := by
    intro p h
    obtain ⟨pr,hp',_⟩ := Nat.mem_primeFactors.mp h
    exact pr.mem_primeFactors (hp'.trans ⟨z^2,hn⟩) (by positivity)
  have sub'' : high d ⊆ high (k*(k+1)) := by
    intro p h
    obtain ⟨h1',h2'⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨sub' h1',h2'⟩
  refine ⟨d,z,⟨h1,hsf,Subset.trans sub' hs,?_⟩,hn⟩
  have cs := card_le_card sub''
  by_cases h4 : (high d).card ≤ 4
  · exact Or.inl h4
  refine Or.inr ⟨by omega,D,h8,hd,hsq,?_,Subset.trans sub'' hE⟩
  symm
  have hsm : insert 2 (high d) ⊆ insert 2 (high (k*(k+1))) := by
    intro p h
    exact mem_insert.mpr ((mem_insert.mp h).imp_right (fun ht => sub'' ht))
  refine eq_of_subset_of_card_le (Subset.trans hsm sub) ?_
  rw [card_insert_of_notMem (by simp [high])]
  omega

theorem narrow_of_census {a b : ℤ} {K : ℕ}
    (h2 : 2 ∈ S) (hsq : Squarefree D) (hd : D.primeFactors ⊆ S)
    (hj : (S \ D.primeFactors).card ≤ 6)
    (ha : Odd a) (hx : 2 < a) (hy : 0 < b) (hn : a^2 - (D:ℤ)*b^2 = 4)
    (hst : S ⊆ T) (hp : ∀ p ∈ T, Nat.Prime p)
    (hc : ∀ d, Admissible S d → Bounded T K d)
    (hgap : 4*(K+1)^2 ≤ D) : ¬ branch (D:ℤ) S := by
  intro hb
  obtain ⟨k,hk,hs,_,e,he,hN⟩ := (smooth_iff_inner hn ha hx hy).mp hb
  obtain ⟨hw,d,z,had,heq⟩ := inner_parameter h2 hsq hd hj hk hs hN
  have hsub : largeSupport T (k*(k+1)) ⊆ high (k*(k+1)) := by
    intro p h
    obtain ⟨ht,h3,hdiv⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(hp p ht).mem_primeFactors hdiv (by positivity),h3⟩
  have hle := hc d had k z hk heq (Subset.trans hs hst) ((card_le_card hsub).trans hw)
  have hlo : D ≤ normFactor k := by
    have h : (D:ℤ) ≤ (normFactor k:ℤ) := by
      rw [hN]
      exact le_mul_of_one_le_right (by positivity) (by nlinarith)
    exact_mod_cast h
  have hlt : normFactor k < 4*(K+1)^2 := by
    unfold normFactor
    exact lt_of_le_of_lt (Nat.sub_le _ _) (by nlinarith)
  omega

#print axioms mod_eight
#print axioms inner_parameter
#print axioms narrow_of_census
end PrimeComplete.Track2.InnerCert
