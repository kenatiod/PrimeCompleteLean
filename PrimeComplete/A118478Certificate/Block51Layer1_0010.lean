import PrimeComplete.A118478Certificate.Block51Layer0_0080
import PrimeComplete.A118478Certificate.Block51Layer0_0081
import PrimeComplete.A118478Certificate.Block51Layer0_0082
import PrimeComplete.A118478Certificate.Block51Layer0_0083
import PrimeComplete.A118478Certificate.Block51Layer0_0084
import PrimeComplete.A118478Certificate.Block51Layer0_0085
import PrimeComplete.A118478Certificate.Block51Layer0_0086
import PrimeComplete.A118478Certificate.Block51Layer0_0087

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0010 : IndexChecks block51Primes (2^183) block51Pre block51Post 1280 1408 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1280 (1280+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0080
  · exact block51_layer0_0081
  · exact block51_layer0_0082
  · exact block51_layer0_0083
  · exact block51_layer0_0084
  · exact block51_layer0_0085
  · exact block51_layer0_0086
  · exact block51_layer0_0087

end PrimeComplete.A118478Certificate.ThresholdTree
