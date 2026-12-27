import PrimeComplete.A118478Certificate.Block51Layer0_0488
import PrimeComplete.A118478Certificate.Block51Layer0_0489
import PrimeComplete.A118478Certificate.Block51Layer0_0490
import PrimeComplete.A118478Certificate.Block51Layer0_0491
import PrimeComplete.A118478Certificate.Block51Layer0_0492
import PrimeComplete.A118478Certificate.Block51Layer0_0493
import PrimeComplete.A118478Certificate.Block51Layer0_0494
import PrimeComplete.A118478Certificate.Block51Layer0_0495

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0061 : IndexChecks block51Primes (2^183) block51Pre block51Post 7808 7936 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7808 (7808+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0488
  · exact block51_layer0_0489
  · exact block51_layer0_0490
  · exact block51_layer0_0491
  · exact block51_layer0_0492
  · exact block51_layer0_0493
  · exact block51_layer0_0494
  · exact block51_layer0_0495

end PrimeComplete.A118478Certificate.ThresholdTree
