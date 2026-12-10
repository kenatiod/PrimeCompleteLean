/-
Copyright (c) 2026 Ken Clements. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ken Clements (with ChatGPT)
-/
import PrimeComplete.PerOrderCertificate

/-!
# Structural coverage of full-support Pell parameters

Mask bit zero denotes the first prime. A zero bit contributes p^2;
a one bit contributes p. The all-zero mask is excluded. Coverage is
proved once for any nodup list, and checked by local consecutive ranges.
No global powerset membership computation is needed.
-/

namespace PrimeComplete.PellCertificate.Compact

open Nat.Stormer
open scoped BigOperators

def maskParameter : List ℕ → ℕ → ℕ
  | [], _ => 1
  | p :: ps, n => (if n % 2 = 0 then p^2 else p) * maskParameter ps (n/2)

/-- Every subset has a mask in range, positive if the subset is nonempty. -/
theorem exists_maskParameter (ps : List ℕ) (hnd : ps.Nodup)
    (O : Finset ℕ) (hO : O ⊆ ps.toFinset) :
    ∃ n : ℕ, n < 2^ps.length ∧ (O.Nonempty → 0 < n) ∧
      maskParameter ps n = parameterFor ps.toFinset O := by
  induction ps generalizing O with
  | nil =>
    have he : O ⊆ ∅ := by simpa using hO
    have he' : O = ∅ := Finset.Subset.antisymm he (Finset.empty_subset _)
    subst O
    exact ⟨0, by decide, by simp, by simp [maskParameter, parameterFor]⟩
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := List.nodup_cons.mp hnd
    have hnot : p ∉ ps.toFinset := by simpa using hp
    have hsub : O.erase p ⊆ ps.toFinset := by
      intro q hq
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
      have hall := hO hmem
      rw [List.toFinset_cons, Finset.mem_insert] at hall
      exact hall.resolve_left hne
    obtain ⟨k, hk, hkpos, hval⟩ := ih hps (O.erase p) hsub
    have htail : parameterFor ps.toFinset (O.erase p) =
        parameterFor ps.toFinset O := by
      unfold parameterFor
      apply Finset.prod_congr rfl
      intro q hq
      have hqp : q ≠ p := by
        intro he
        subst q
        exact hnot hq
      simp [Finset.mem_erase, hqp]
    have hprod : parameterFor (p :: ps).toFinset O =
        p^(if p ∈ O then 1 else 2) * parameterFor ps.toFinset (O.erase p) := by
      rw [htail]
      unfold parameterFor
      rw [List.toFinset_cons, Finset.prod_insert hnot]
    by_cases hpO : p ∈ O
    · refine ⟨2*k+1, ?_, by omega, ?_⟩
      · simp only [List.length_cons, pow_succ]
        omega
      · have hm : (2*k+1)%2 = 1 := by omega
        have hd : (2*k+1)/2 = k := by omega
        rw [hprod]
        simp [maskParameter, hm, hd, hval, hpO]
    · refine ⟨2*k, ?_, ?_, ?_⟩
      · simp only [List.length_cons, pow_succ]
        omega
      · intro hne
        obtain ⟨q,hq⟩ := hne
        have hqp : q ≠ p := by
          intro he
          subst q
          exact hpO hq
        have hk' := hkpos ⟨q, Finset.mem_erase.mpr ⟨hqp,hq⟩⟩
        omega
      · have hm : (2*k)%2 = 0 := by omega
        have hd : (2*k)/2 = k := by omega
        rw [hprod]
        simp [maskParameter, hm, hd, hval, hpO]

/-- A parameter from the nonempty-subset space has a positive mask. -/
theorem parameterSpace_exists_mask (ps : List ℕ) (hnd : ps.Nodup)
    {d : ℕ} (hd : d ∈ parameterSpace ps.toFinset) :
    ∃ n : ℕ, 1 ≤ n ∧ n < 2^ps.length ∧ maskParameter ps n = d := by
  obtain ⟨O, hO, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp hO
  obtain ⟨n, hn, hpos, he⟩ := exists_maskParameter ps hnd O
    (Finset.mem_powerset.mp hsub)
  exact ⟨n, hpos (Finset.nonempty_iff_ne_empty.mpr hne), hn, he⟩

def maskPrimes (r : ℕ) : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61].take r

theorem maskPrimes_check :
    ∀ i : Fin 19, (maskPrimes i.val).Nodup ∧
      (maskPrimes i.val).length = i.val ∧
      (maskPrimes i.val).toFinset = smallSupport i.val := by
  decide +kernel

/-- Local, half-open range of masks whose parameters have certified bounds. -/
def MaskRangeBounds (bound : ℕ) (ps : List ℕ) (lo hi : ℕ) : Prop :=
  ∀ n : ℕ, lo ≤ n → n < hi → ParameterBound bound (maskParameter ps n)

/-- Local equality check uses only the masks in this chunk, not a global
powerset or a global finite-set membership test. -/
theorem maskRangeBounds_of_parameters {bound lo hi : ℕ} {ps ds : List ℕ}
    (he : (List.range (hi-lo)).map (fun i => maskParameter ps (lo+i)) = ds)
    (hb : ParameterBounds bound ds) :
    MaskRangeBounds bound ps lo hi := by
  intro n hn hh
  apply hb
  rw [← he]
  apply List.mem_map.mpr
  refine ⟨n-lo, List.mem_range.mpr (by omega), ?_⟩
  congr 1
  omega

/-- Adjacent ranges compose by a proof, not by rechecking their rows. -/
theorem maskRangeBounds_append {bound lo mid hi : ℕ} {ps : List ℕ}
    (ha : MaskRangeBounds bound ps lo mid)
    (hb : MaskRangeBounds bound ps mid hi) :
    MaskRangeBounds bound ps lo hi := by
  intro n hn hh
  by_cases h : n < mid
  · exact ha n hn h
  · exact hb n (by omega) hh

/-- Structural coverage plus the original Pell soundness proof. -/
theorem orderBoundAt_of_maskRangeBounds {r bound : ℕ} (hr : r ≤ 18)
    (h : MaskRangeBounds bound (maskPrimes r) 1 (2^r)) :
    OrderBoundAt r bound := by
  intro m hm
  let d := pellParameter (primeSupport r) (consecutivePellNumber m)
  let y := pellSquareFactor (primeSupport r) (consecutivePellNumber m)
  have hspec := maskPrimes_check ⟨r, by omega⟩
  have hd : d ∈ parameterSpace (maskPrimes r).toFinset := by
    rw [hspec.2.2, smallSupport_eq hr]
    exact actual_parameter_mem hm
  obtain ⟨n, hn, hlt, he⟩ := parameterSpace_exists_mask _ hspec.1 hd
  rw [hspec.2.1] at hlt
  have hbound := h n hn hlt
  rw [he] at hbound
  have h2 := two_mem_primeSupport (primeComplete_order_pos hm)
  have hxy : (2*m+1)^2 = 1+d*y^2 :=
    consecutive_pell_equation h2 hm.1.1 hm.1.2
  have hy : 0 < y := pellSquareFactor_pos_of_consecutive h2 hm.1.1 hm.1.2
  have hs : ∀ p : ℕ, p.Prime → p ∣ y → p ∣ d :=
    fun p hp hdvd => prime_dvd_pellParameter_of_dvd_pellSquareFactor hp hdvd
  have hx := hbound (2*m+1) y
    (show 1 < 2*m+1 by have := smoothPairs_pos hm.1; omega) hy hxy hs
  omega

end PrimeComplete.PellCertificate.Compact
