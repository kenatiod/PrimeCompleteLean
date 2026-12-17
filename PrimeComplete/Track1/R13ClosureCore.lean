import PrimeComplete.A118478Certificate.Block22Assembly
import PrimeComplete.A118478Certificate.Block24Assembly
import PrimeComplete.A118478Certificate.Block27Assembly
import PrimeComplete.A118478Certificate.Block30Assembly
import PrimeComplete.Track1.R13Bridge
import PrimeComplete.Track1.R17AnalyticRegion

/-! The inexpensive mathematical assembly. The four distributed block
bounds are explicit inputs here; R13Closure supplies them from the
actual kernel-checked declarations. No generated certificates are
imported by the ordinary root build. -/
namespace PrimeComplete.R13
open ExactThreshold
open A118478Certificate.ThresholdTree

theorem separation_20_58
    (h35 : (2 : ℕ)^125 < A118478 35)
    (h39 : (2 : ℕ)^142 < A118478 39)
    (h45 : (2 : ℕ)^162 < A118478 45)
    (h51 : (2 : ℕ)^183 < A118478 51)
    {r : ℕ} (hr : 20 ≤ r) (h58 : r ≤ 58) :
    (67/20 : ℝ) * (orderPrime r : ℝ) ^ (1 / (3/2 : ℝ)) + (-27/2 : ℝ) <
      Real.log (A118478 r : ℝ) := by
  by_cases h21 : r ≤ 21
  · exact separation_of_A118478_block (κ := (3/2 : ℝ)) (C := (67/20 : ℝ))
      (B := (-27/2 : ℝ)) (by norm_num) (by norm_num)
      (show 20 ≤ r by omega) (show r ≤ 21 by omega)
      (L := (2 : ℕ)^65) (by positivity) block20_exclusion.le primary_20_21_threshold
  by_cases h23 : r ≤ 23
  · exact separation_of_A118478_block (κ := (3/2 : ℝ)) (C := (67/20 : ℝ))
      (B := (-27/2 : ℝ)) (by norm_num) (by norm_num)
      (show 22 ≤ r by omega) (show r ≤ 23 by omega)
      (L := (2 : ℕ)^73) (by positivity) block22_indexed.le primary_22_23_threshold
  by_cases h26 : r ≤ 26
  · exact separation_of_A118478_block (κ := (3/2 : ℝ)) (C := (67/20 : ℝ))
      (B := (-27/2 : ℝ)) (by norm_num) (by norm_num)
      (show 24 ≤ r by omega) (show r ≤ 26 by omega)
      (L := (2 : ℕ)^86) (by positivity) block24_indexed.le primary_24_26_threshold
  by_cases h29 : r ≤ 29
  · exact separation_of_A118478_block (κ := (3/2 : ℝ)) (C := (67/20 : ℝ))
      (B := (-27/2 : ℝ)) (by norm_num) (by norm_num)
      (show 27 ≤ r by omega) (show r ≤ 29 by omega)
      (L := (2 : ℕ)^91) (by positivity) block27_indexed.le primary_27_29_threshold
  by_cases h34 : r ≤ 34
  · exact separation_of_A118478_block (κ := (3/2 : ℝ)) (C := (67/20 : ℝ))
      (B := (-27/2 : ℝ)) (by norm_num) (by norm_num)
      (show 30 ≤ r by omega) (show r ≤ 34 by omega)
      (L := (2 : ℕ)^111) (by positivity) block30_indexed.le primary_30_34_threshold
  by_cases h38 : r ≤ 38
  · exact separation_of_A118478_block (κ := (3/2 : ℝ)) (C := (67/20 : ℝ))
      (B := (-27/2 : ℝ)) (by norm_num) (by norm_num)
      (show 35 ≤ r by omega) (show r ≤ 38 by omega)
      (L := (2 : ℕ)^125) (by positivity) h35.le primary_35_38_threshold
  by_cases h44 : r ≤ 44
  · exact separation_of_A118478_block (κ := (3/2 : ℝ)) (C := (67/20 : ℝ))
      (B := (-27/2 : ℝ)) (by norm_num) (by norm_num)
      (show 39 ≤ r by omega) (show r ≤ 44 by omega)
      (L := (2 : ℕ)^142) (by positivity) h39.le primary_39_44_threshold
  by_cases h50 : r ≤ 50
  · exact separation_of_A118478_block (κ := (3/2 : ℝ)) (C := (67/20 : ℝ))
      (B := (-27/2 : ℝ)) (by norm_num) (by norm_num)
      (show 45 ≤ r by omega) (show r ≤ 50 by omega)
      (L := (2 : ℕ)^162) (by positivity) h45.le primary_45_50_threshold
  exact separation_of_A118478_block (κ := (3/2 : ℝ)) (C := (67/20 : ℝ))
      (B := (-27/2 : ℝ)) (by norm_num) (by norm_num)
      (show 51 ≤ r by omega) (show r ≤ 58 by omega)
      (L := (2 : ℕ)^183) (by positivity) h51.le primary_51_58_threshold

/-- All orders above thirteen are excluded under the R13 hypothesis,
provided the four explicitly identified distributed bounds are supplied. -/
theorem exclude_above13
    (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2))
    (h35 : (2 : ℕ)^125 < A118478 35)
    (h39 : (2 : ℕ)^142 < A118478 39)
    (h45 : (2 : ℕ)^162 < A118478 45)
    (h51 : (2 : ℕ)^183 < A118478 51) :
    ∀ r : ℕ, 13 < r → OrderExcluded r := by
  intro r hr
  by_cases h17 : r ≤ 17
  · exact exclude14_17 hX r hr h17
  have hX17 : TailEffectiveX1Z 17 (3/2) (67/20) (-27/2) :=
    TailEffectiveX1Z.mono_cutoff (by decide : 13 ≤ 17) hX
  by_cases h19 : r ≤ 19
  · have h : r = 18 ∨ r = 19 := by omega
    rcases h with rfl | rfl
    · exact R17.exclude18 hX17
    · exact R17.exclude19 hX17
  apply orderExcluded_of_tail_separation hX (by decide : 0 < 13) hr
  by_cases h58 : r ≤ 58
  · exact separation_20_58 h35 h39 h45 h51 (by omega) h58
  · exact R17.separation_from_59 (by omega)

end PrimeComplete.R13
