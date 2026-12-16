import PrimeComplete.A118478Certificate.Block51Layer0_0328
import PrimeComplete.A118478Certificate.Block51Layer0_0329
import PrimeComplete.A118478Certificate.Block51Layer0_0330
import PrimeComplete.A118478Certificate.Block51Layer0_0331
import PrimeComplete.A118478Certificate.Block51Layer0_0332
import PrimeComplete.A118478Certificate.Block51Layer0_0333
import PrimeComplete.A118478Certificate.Block51Layer0_0334
import PrimeComplete.A118478Certificate.Block51Layer0_0335

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0041 : IndexChecks block51Primes (2^183) block51Pre block51Post 5248 5376 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5248 (5248+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0328
  · exact block51_layer0_0329
  · exact block51_layer0_0330
  · exact block51_layer0_0331
  · exact block51_layer0_0332
  · exact block51_layer0_0333
  · exact block51_layer0_0334
  · exact block51_layer0_0335

end PrimeComplete.A118478Certificate.ThresholdTree
