import PrimeComplete.A118478Certificate.Block51Layer0_0496
import PrimeComplete.A118478Certificate.Block51Layer0_0497
import PrimeComplete.A118478Certificate.Block51Layer0_0498
import PrimeComplete.A118478Certificate.Block51Layer0_0499
import PrimeComplete.A118478Certificate.Block51Layer0_0500
import PrimeComplete.A118478Certificate.Block51Layer0_0501
import PrimeComplete.A118478Certificate.Block51Layer0_0502
import PrimeComplete.A118478Certificate.Block51Layer0_0503

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0062 : IndexChecks block51Primes (2^183) block51Pre block51Post 7936 8064 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7936 (7936+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0496
  · exact block51_layer0_0497
  · exact block51_layer0_0498
  · exact block51_layer0_0499
  · exact block51_layer0_0500
  · exact block51_layer0_0501
  · exact block51_layer0_0502
  · exact block51_layer0_0503

end PrimeComplete.A118478Certificate.ThresholdTree
