import PrimeComplete.A118478Certificate.Block51Layer0_0120
import PrimeComplete.A118478Certificate.Block51Layer0_0121
import PrimeComplete.A118478Certificate.Block51Layer0_0122
import PrimeComplete.A118478Certificate.Block51Layer0_0123
import PrimeComplete.A118478Certificate.Block51Layer0_0124
import PrimeComplete.A118478Certificate.Block51Layer0_0125
import PrimeComplete.A118478Certificate.Block51Layer0_0126
import PrimeComplete.A118478Certificate.Block51Layer0_0127

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0015 : IndexChecks block51Primes (2^183) block51Pre block51Post 1920 2048 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1920 (1920+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0120
  · exact block51_layer0_0121
  · exact block51_layer0_0122
  · exact block51_layer0_0123
  · exact block51_layer0_0124
  · exact block51_layer0_0125
  · exact block51_layer0_0126
  · exact block51_layer0_0127

end PrimeComplete.A118478Certificate.ThresholdTree
