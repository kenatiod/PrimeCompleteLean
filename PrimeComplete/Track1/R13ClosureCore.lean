import PrimeComplete.A118478Certificate.Block22Assembly
import PrimeComplete.A118478Certificate.Block24Assembly
import PrimeComplete.A118478Certificate.Block27Assembly
import PrimeComplete.A118478Certificate.Block30Assembly
import PrimeComplete.Track1.R13Bounds

namespace PrimeComplete.R13
open A118478Certificate.ThresholdTree

theorem separation_20_58
    (h35 : (2 : ℕ)^125 < A118478 35)
    (h39 : (2 : ℕ)^142 < A118478 39)
    (h45 : (2 : ℕ)^162 < A118478 45)
    (h51 : (2 : ℕ)^183 < A118478 51)
    {r : ℕ} (hr : 20 ≤ r) (h58 : r ≤ 58) :
    (67/20 : ℝ) * (orderPrime r : ℝ) ^ (1 / (3/2 : ℝ)) + (-27/2 : ℝ) <
      Real.log (A118478 r : ℝ) :=
  Bounds.separation_20_58 block20_exclusion block22_indexed block24_indexed block27_indexed block30_indexed
    h35 h39 h45 h51 hr h58

theorem exclude_above13
    (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2))
    (h35 : (2 : ℕ)^125 < A118478 35)
    (h39 : (2 : ℕ)^142 < A118478 39)
    (h45 : (2 : ℕ)^162 < A118478 45)
    (h51 : (2 : ℕ)^183 < A118478 51) :
    ∀ r : ℕ, 13 < r → OrderExcluded r :=
  Bounds.exclude_above13 hX block20_exclusion block22_indexed block24_indexed block27_indexed block30_indexed
    h35 h39 h45 h51

end PrimeComplete.R13
