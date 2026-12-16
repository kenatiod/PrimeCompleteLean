import PrimeComplete.A118478Certificate.Block51Layer0_0224
import PrimeComplete.A118478Certificate.Block51Layer0_0225
import PrimeComplete.A118478Certificate.Block51Layer0_0226
import PrimeComplete.A118478Certificate.Block51Layer0_0227
import PrimeComplete.A118478Certificate.Block51Layer0_0228
import PrimeComplete.A118478Certificate.Block51Layer0_0229
import PrimeComplete.A118478Certificate.Block51Layer0_0230
import PrimeComplete.A118478Certificate.Block51Layer0_0231

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0028 : IndexChecks block51Primes (2^183) block51Pre block51Post 3584 3712 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3584 (3584+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0224
  · exact block51_layer0_0225
  · exact block51_layer0_0226
  · exact block51_layer0_0227
  · exact block51_layer0_0228
  · exact block51_layer0_0229
  · exact block51_layer0_0230
  · exact block51_layer0_0231

end PrimeComplete.A118478Certificate.ThresholdTree
