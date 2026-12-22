import PrimeComplete.Track1.R13Bounds
import PrimeComplete.Mitm.SmallBounds
import PrimeComplete.Mitm.Hybrid35
import PrimeComplete.Mitm.Hybrid39
import PrimeComplete.Mitm.Hybrid45
import PrimeComplete.Mitm.Hybrid51

namespace PrimeComplete.Mitm.Light

/-- Same R13 input, including cutoff, as the released closure. -/
theorem above13 (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2)) :
    ∀ r : ℕ, 13 < r → OrderExcluded r :=
  R13.Bounds.exclude_above13 hX
    block20_indexed block22_indexed block24_indexed block27_indexed block30_indexed
    Hybrid.block35_indexed Hybrid.block39_indexed Hybrid.block45_indexed Hybrid.block51_indexed

end PrimeComplete.Mitm.Light
