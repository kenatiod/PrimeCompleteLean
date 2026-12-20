import PrimeComplete.Track2.SixOmissions

namespace PrimeComplete.Track2.InnerCert
open Finset Cubic

def omittedProduct (S E : Finset ℕ) := ∏ p ∈ S \ insert 2 E, p

def edgeTest (S E : Finset ℕ) : Prop :=
  omittedProduct S E % 8 = 5 ∧ E ⊆ eligible (omittedProduct S E : ℤ) S

/-- Generate the union once. The small sets may use any prime through
191. The five-element sets must pass at least one level-specific test. -/
def selected (E : Finset ℕ) : Prop :=
  (∀ p ∈ E, 3 < p) ∧ ((E ⊆ initial 43 ∧ E.card ≤ 4) ∨
    E.card = 5 ∧ ∃ s : ℕ, 24 ≤ s ∧ s ≤ 43 ∧ E ⊆ initial s ∧ edgeTest (initial s) E)

def RowsCover : Prop :=
  ∀ E, selected E → ∀ U : Finset ℕ, U ⊆ {2,3} → 1 < ∏ p ∈ U ∪ E, p →
    Bounded (initial 43) 25632980991 (∏ p ∈ U ∪ E, p)

theorem selected_high {s d : ℕ} (hs : 24 ≤ s) (ht : s ≤ 43)
    (ha : Admissible (initial s) d) : selected (high d) := by
  obtain ⟨_,_,hd,hc⟩ := ha
  have hsub : high d ⊆ initial s := fun _ h => hd (mem_filter.mp h).1
  refine ⟨fun _ h => (mem_filter.mp h).2,?_⟩
  rcases hc with h4|⟨h5,D,h8,hD,hsq,hmiss,hE⟩
  · exact Or.inl ⟨Subset.trans hsub (support_sizes s hs ht).2.2.1,h4⟩
  · refine Or.inr ⟨h5,s,hs,ht,hsub,?_⟩
    have eq : initial s \ insert 2 (high d) = D.primeFactors := by
      rw [← hmiss]
      ext p
      simp only [mem_sdiff]
      by_cases hp : p ∈ D.primeFactors
      · exact iff_of_true ⟨hD hp,fun h => h.2 hp⟩ hp
      · tauto
    unfold edgeTest omittedProduct
    rw [eq,Nat.prod_primeFactors_of_squarefree hsq]
    exact ⟨h8,hE⟩

theorem table_of_rows (hc : RowsCover) : SixTable := by
  intro s hs ht d hd
  have hh := selected_high hs ht hd
  let U := d.primeFactors.filter fun p => p ≤ 3
  have hu : U ⊆ ({2,3} : Finset ℕ) := by
    intro p h
    obtain ⟨hm,h3⟩ := mem_filter.mp h
    have h2 := (Nat.mem_primeFactors.mp hm).1.two_le
    simp only [mem_insert,mem_singleton]
    omega
  have he : U ∪ high d = d.primeFactors := by
    ext p
    simp only [U,high,mem_union,mem_filter]
    by_cases h : p ≤ 3
    · simp [h,not_lt.mpr h]
    · simp [h,lt_of_not_ge h]
  have prod : (∏ p ∈ U ∪ high d, p) = d := by
    rw [he,Nat.prod_primeFactors_of_squarefree hd.2.1]
  have H := hc _ hh U hu
  rw [prod] at H
  exact H hd.1

theorem six_of_rows (hc : RowsCover) {s D : ℕ} {a b : ℤ}
    (hs : 24 ≤ s) (ht : s ≤ 43) (hsq : Squarefree D)
    (hd : D.primeFactors ⊆ initial s) (hj : (initial s \ D.primeFactors).card ≤ 6)
    (ha : Odd a) (hx : 2 < a) (hy : 0 < b) (hn : a^2 - (D:ℤ)*b^2 = 4) :
    ¬ branch (D:ℤ) (initial s) :=
  six_of_table (table_of_rows hc) hs ht hsq hd hj ha hx hy hn

#print axioms selected_high
#print axioms table_of_rows
end PrimeComplete.Track2.InnerCert
