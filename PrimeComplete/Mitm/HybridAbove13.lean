import PrimeComplete.Track1.R13ClosureCore
import PrimeComplete.Mitm.Hybrid35
import PrimeComplete.Mitm.Hybrid39
import PrimeComplete.Mitm.Hybrid45
import PrimeComplete.Mitm.Hybrid51

namespace PrimeComplete.Mitm.Hybrid

/-- Same R13 input, including cutoff, as the released closure. -/
theorem above13 (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2)) :
    ∀ r : ℕ, 13 < r → OrderExcluded r :=
  R13.exclude_above13 hX block35_indexed block39_indexed block45_indexed block51_indexed

end PrimeComplete.Mitm.Hybrid
