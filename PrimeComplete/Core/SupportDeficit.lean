/-
Copyright (c) 2026 Ken Clements. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ken Clements (with ChatGPT)
-/
import PrimeComplete.Spine
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Exact-integer support-deficit lemma (SDL)

For a finite allowed prime support S and a decomposition M = D * z^2,
let C = S \\ D.primeFactors be the complementary support and let
R = C \\ z.primeFactors be the missing support. The supplied complementary
primes have product dividing z. If at most d primes are missing, their
product is at most H_d, the maximum product of a subset of C of cardinality
at most d. For a set of primes, H_d is the product of the largest
min(d, C.card) primes (empty product 1).

Consequently E = prod C <= z * H_d if the deficit is at most d.
Its strict contrapositive is the refined support-deficit lemma.
The generic arithmetic lemma does not need squarefreeness or consecutivity;
the indexed corollaries identify E = P_r / D for squarefree D, and the
deficit with r - omega(M) under the smoothness hypothesis.

No search results, analytic conjectures, native_decide, or eventual
separation assumptions enter these proofs. SDL does not itself prove
permanent exclusion.
-/

namespace PrimeComplete

open scoped BigOperators

/-- Required primes not already carried by the squarefree core. -/
def complementaryPrimes (S : Finset ℕ) (D : ℕ) : Finset ℕ :=
  S \\ D.primeFactors

/-- Required primes not carried by either factor in D * z^2. -/
def missingPrimes (S : Finset ℕ) (D z : ℕ) : Finset ℕ :=
  complementaryPrimes S D \\ z.primeFactors

/-- Number of missing required primes. -/
def supportDeficit (S : Finset ℕ) (D z : ℕ) : ℕ :=
  (missingPrimes S D z).card

/-- Product of all complementary primes. -/
def complementaryProduct (S : Finset ℕ) (D : ℕ) : ℕ :=
  ∏ p ∈ complementaryPrimes S D, p

/-- Exact maximum product over subsets of size at most d.
For a prime set this is the product of the largest min(d, S.card)
elements. The empty subset contributes 1, including when d = 0. -/
def largestSubsetProduct (S : Finset ℕ) (d : ℕ) : ℕ :=
  (S.powerset.filter fun T => T.card ≤ d).sup fun T => ∏ p ∈ T, p

theorem prod_le_largestSubsetProduct {S T : Finset ℕ} {d : ℕ}
    (hT : T ⊆ S) (hd : T.card ≤ d) :
    (∏ p ∈ T, p) ≤ largestSubsetProduct S d := by
  unfold largestSubsetProduct
  exact Finset.le_sup (f := fun T : Finset ℕ => ∏ p ∈ T, p)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT, hd⟩)

@[simp] theorem largestSubsetProduct_zero (S : Finset ℕ) :
    largestSubsetProduct S 0 = 1 := by
  apply le_antisymm
  · unfold largestSubsetProduct
    apply Finset.sup_le_iff.mpr
    intro T hT
    have hc := (Finset.mem_filter.mp hT).2
    have he : T = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [he]
  · simpa using (prod_le_largestSubsetProduct
      (S := S) (T := ∅) (d := 0) (by simp) (by simp))

/-- The primes in C that are supplied by z have product dividing z. -/
theorem suppliedComplement_dvd (C : Finset ℕ) (z : ℕ) :
    (∏ p ∈ C ∩ z.primeFactors, p) ∣ z := by
  let F := C ∩ z.primeFactors
  have hF : F ⊆ z.primeFactors := by
    intro p hp
    exact (Finset.mem_inter.mp hp).2
  have hprod : (∏ p ∈ F, p) ∣ ∏ p ∈ z.primeFactors, p := by
    refine ⟨∏ p ∈ z.primeFactors \\ F, p, ?_⟩
    rw [mul_comm]
    exact (Finset.prod_sdiff (f := fun p : ℕ => p) hF).symm
  exact hprod.trans (Nat.prod_primeFactors_dvd z)

/-- Partition of the complementary product into supplied and missing primes. -/
theorem complementaryProduct_factor (S : Finset ℕ) (D z : ℕ) :
    complementaryProduct S D =
      (∏ p ∈ missingPrimes S D z, p) *
        (∏ p ∈ complementaryPrimes S D ∩ z.primeFactors, p) := by
  let C := complementaryPrimes S D
  let F := C ∩ z.primeFactors
  have hF : F ⊆ C := by
    intro p hp
    exact (Finset.mem_inter.mp hp).1
  have he : C \\ F = missingPrimes S D z := by
    ext p
    simp only [F, missingPrimes, C, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have h := Finset.prod_sdiff (f := fun p : ℕ => p) hF
  rw [he] at h
  exact h.symm

/-- Direct inequality underlying SDL. If at most d required primes are
missing, E is at most z times the largest product of at most d
complementary primes. No prime or squarefree assumptions on S or D
are needed for this finite-support argument. -/
theorem complementaryProduct_le_mul_largestSubsetProduct
    {S : Finset ℕ} {D z d : ℕ} (hz : 0 < z)
    (hd : supportDeficit S D z ≤ d) :
    complementaryProduct S D ≤
      z * largestSubsetProduct (complementaryPrimes S D) d := by
  have hsub : missingPrimes S D z ⊆ complementaryPrimes S D := by
    intro p hp
    exact (Finset.mem_sdiff.mp hp).1
  have hR := prod_le_largestSubsetProduct hsub hd
  have hG := Nat.le_of_dvd hz (suppliedComplement_dvd (complementaryPrimes S D) z)
  rw [complementaryProduct_factor S D z, mul_comm z]
  exact Nat.mul_le_mul hR hG

/-- Refined exact-integer SDL: z * H_d < E forces at least d+1 missing
required primes. -/
theorem supportDeficit_ge_succ_of_mul_lt
    {S : Finset ℕ} {D z d : ℕ} (hz : 0 < z)
    (h : z * largestSubsetProduct (complementaryPrimes S D) d <
      complementaryProduct S D) :
    d + 1 ≤ supportDeficit S D z := by
  by_contra hn
  have hd : supportDeficit S D z ≤ d := by omega
  exact (not_lt_of_ge (complementaryProduct_le_mul_largestSubsetProduct hz hd)) h

/-- The original magnitude test is the d = 0 instance. -/
theorem supportDeficit_pos_of_lt_complementaryProduct
    {S : Finset ℕ} {D z : ℕ} (hz : 0 < z)
    (h : z < complementaryProduct S D) :
    0 < supportDeficit S D z := by
  have he : z * largestSubsetProduct (complementaryPrimes S D) 0 <
      complementaryProduct S D := by simpa using h
  exact supportDeficit_ge_succ_of_mul_lt hz he

/-- The missing support is exactly the difference between the required
support and the prime factors of the product. -/
theorem missingPrimes_eq_sdiff {S : Finset ℕ} {D z : ℕ}
    (hD : D ≠ 0) (hz : z ≠ 0) :
    missingPrimes S D z = S \\ (D * z^2).primeFactors := by
  rw [Nat.primeFactors_mul hD (pow_ne_zero 2 hz),
    Nat.primeFactors_pow z (by decide : (2 : ℕ) ≠ 0)]
  ext p
  simp only [missingPrimes, complementaryPrimes, Finset.mem_sdiff, Finset.mem_union]
  tauto

/-- With S = the first r primes and a smooth product, the missing count
is the usual r - omega(M). When r is the greatest-prime index, this is
iota(M) - omega(M). -/
theorem supportDeficit_eq_order_sub_card {r D z : ℕ}
    (hD : D ≠ 0) (hz : z ≠ 0)
    (hs : (D * z^2).primeFactors ⊆ primeSupport r) :
    supportDeficit (primeSupport r) D z =
      r - (D * z^2).primeFactors.card := by
  rw [supportDeficit, missingPrimes_eq_sdiff hD hz,
    Finset.card_sdiff_of_subset hs, primeSupport_card]

/-- For a squarefree core carried by the allowed support, the finite-set
product E is exactly P_r / D. -/
theorem complementaryProduct_eq_primorial_div {r D : ℕ}
    (hD : Squarefree D) (hs : D.primeFactors ⊆ primeSupport r) :
    complementaryProduct (primeSupport r) D = primorial r / D := by
  have h := Finset.prod_sdiff (f := fun p : ℕ => p) hs
  rw [Nat.prod_primeFactors_of_squarefree hD] at h
  change complementaryProduct (primeSupport r) D * D = primorial r at h
  exact (Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hD.ne_zero)
    (by simpa [mul_comm] using h.symm)).symm

/-- Exact-integer SDL in the notation E = P_r / D and Delta = r - omega(M).
It works for any positive smooth product M = D * z^2 with squarefree D. -/
theorem refined_support_deficit {r D z d : ℕ}
    (hD : Squarefree D) (hz : 0 < z)
    (hs : (D * z^2).primeFactors ⊆ primeSupport r)
    (h : z * largestSubsetProduct (complementaryPrimes (primeSupport r) D) d <
      primorial r / D) :
    d + 1 ≤ r - (D * z^2).primeFactors.card := by
  have hDs : D.primeFactors ⊆ primeSupport r := by
    apply Finset.Subset.trans _ hs
    exact Nat.primeFactors_mono (dvd_mul_right D (z^2))
      (mul_ne_zero hD.ne_zero (pow_ne_zero 2 hz.ne'))
  rw [← complementaryProduct_eq_primorial_div hD hDs] at h
  rw [← supportDeficit_eq_order_sub_card hD.ne_zero hz.ne' hs]
  exact supportDeficit_ge_succ_of_mul_lt hz h

/-- A positive support deficit excludes order-r prime completeness of a
consecutive product. This connects SDL to the existing indexed spine. -/
theorem not_primeComplete_of_supportDeficit_pos {r m D z : ℕ}
    (hm : m*(m+1) = D*z^2) (hD : D ≠ 0) (hz : z ≠ 0)
    (hd : 0 < supportDeficit (primeSupport r) D z) :
    ¬ primeComplete r m := by
  intro hpc
  have hsupport : (D*z^2).primeFactors = primeSupport r := by
    ext p
    constructor
    · intro hp
      exact (primeComplete_iff_support.mp hpc p (Nat.prime_of_mem_primeFactors hp)).mp
        (hm ▸ Nat.dvd_of_mem_primeFactors hp)
    · intro hp
      have hprime := (mem_primeSupport.mp hp).2
      have hdvd := (primeComplete_iff_support.mp hpc p hprime).mpr hp
      rw [hm] at hdvd
      exact hprime.mem_primeFactors hdvd (mul_ne_zero hD (pow_ne_zero 2 hz))
  rw [supportDeficit, missingPrimes_eq_sdiff hD hz, hsupport] at hd
  simpa using hd

/-- Direct SDL-based exclusion of a candidate of specified order. -/
theorem not_primeComplete_of_sdl {r m D z d : ℕ}
    (hm : m*(m+1) = D*z^2) (hD : D ≠ 0) (hz : 0 < z)
    (h : z * largestSubsetProduct (complementaryPrimes (primeSupport r) D) d <
      complementaryProduct (primeSupport r) D) :
    ¬ primeComplete r m := by
  apply not_primeComplete_of_supportDeficit_pos hm hD hz.ne'
  have hd := supportDeficit_ge_succ_of_mul_lt hz h
  omega

end PrimeComplete
