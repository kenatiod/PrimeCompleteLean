import PrimeComplete.Track1.R13ClosureCore
import PrimeComplete.Mitm.Block35
import PrimeComplete.Mitm.Block39
import PrimeComplete.Mitm.Block45
import PrimeComplete.Mitm.Block51

namespace PrimeComplete.Mitm

/-- Same R13 input, including cutoff, as the released closure. -/
theorem above13 (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2)) :
    ∀ r : ℕ, 13 < r → OrderExcluded r :=
  R13.exclude_above13 hX block35_indexed block39_indexed block45_indexed block51_indexed

end PrimeComplete.Mitm
