import PrimeComplete.Track2.InnerCoverage

namespace PrimeComplete.Track2.InnerCert
open Finset Cubic

def primes191 : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,
   97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191]

def initial (s : ℕ) := (primes191.take s).toFinset

/-- The remaining census premise is explicit. A finite replay by itself
does not discharge the universal quantifier over Admissible. -/
def SixTable : Prop :=
  ∀ s : ℕ, 24 ≤ s → s ≤ 43 → ∀ d, Admissible (initial s) d →
    Bounded (initial 43) 25632980991 d

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem support_sizes (s : ℕ) (hs : 24 ≤ s) (ht : s ≤ 43) :
    2 ∈ initial s ∧ initial 18 ⊆ initial s ∧ initial s ⊆ initial 43 ∧
    (initial 18).card + 6 ≤ (initial s).card ∧
    ∀ p ∈ initial s \ initial 18, 61 ≤ p := by
  have small : ∀ i : Fin 20, 2 ∈ initial (24+i.val) ∧
      initial 18 ⊆ initial (24+i.val) ∧ initial (24+i.val) ⊆ initial 43 ∧
      (initial 18).card + 6 ≤ (initial (24+i.val)).card ∧
      ∀ p ∈ initial (24+i.val) \ initial 18, 61 ≤ p := by decide +kernel
  have H := small ⟨s-24,by omega⟩
  change 2 ∈ initial (24+(s-24)) ∧ initial 18 ⊆ initial (24+(s-24)) ∧ initial (24+(s-24)) ⊆ initial 43 ∧ (initial 18).card + 6 ≤ (initial (24+(s-24))).card ∧ ∀ p ∈ initial (24+(s-24)) \ initial 18, 61 ≤ p at H
  rw [show 24+(s-24) = s by omega] at H
  exact H

theorem six_of_table (hc : SixTable) {s D : ℕ} {a b : ℤ}
    (hs : 24 ≤ s) (ht : s ≤ 43) (hsq : Squarefree D)
    (hd : D.primeFactors ⊆ initial s) (hj : (initial s \ D.primeFactors).card ≤ 6)
    (ha : Odd a) (hx : 2 < a) (hy : 0 < b) (hn : a^2 - (D:ℤ)*b^2 = 4) :
    ¬ branch (D:ℤ) (initial s) := by
  obtain ⟨h2,h18,h43,hsz,hhi⟩ := support_sizes s hs ht
  have hlo : ∀ p ∈ initial 18, p ≤ 61 := by decide +kernel
  have hp : ∀ p ∈ initial 43, Nat.Prime p := by decide +kernel
  have hsmall : 4*((25632980991:ℕ)+1)^2 ≤ ∏ p ∈ initial 18, p := by decide +kernel
  have hgap := hsmall.trans (initial_product_le hd h18 hj hsz (by decide : 1 ≤ 61) hlo hhi)
  rw [Nat.prod_primeFactors_of_squarefree hsq] at hgap
  exact narrow_of_census h2 hsq hd hj ha hx hy hn h43 hp (hc s hs ht) hgap

#print axioms support_sizes
#print axioms six_of_table
end PrimeComplete.Track2.InnerCert
