import PrimeComplete.A118478Certificate.Block51Layer0_0256
import PrimeComplete.A118478Certificate.Block51Layer0_0257
import PrimeComplete.A118478Certificate.Block51Layer0_0258
import PrimeComplete.A118478Certificate.Block51Layer0_0259
import PrimeComplete.A118478Certificate.Block51Layer0_0260
import PrimeComplete.A118478Certificate.Block51Layer0_0261
import PrimeComplete.A118478Certificate.Block51Layer0_0262
import PrimeComplete.A118478Certificate.Block51Layer0_0263

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0032 : IndexChecks block51Primes (2^183) block51Pre block51Post 4096 4224 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4096 (4096+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0256
  · exact block51_layer0_0257
  · exact block51_layer0_0258
  · exact block51_layer0_0259
  · exact block51_layer0_0260
  · exact block51_layer0_0261
  · exact block51_layer0_0262
  · exact block51_layer0_0263

end PrimeComplete.A118478Certificate.ThresholdTree
