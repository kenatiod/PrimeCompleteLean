import PrimeComplete.A118478Certificate.Block51Layer0_0152
import PrimeComplete.A118478Certificate.Block51Layer0_0153
import PrimeComplete.A118478Certificate.Block51Layer0_0154
import PrimeComplete.A118478Certificate.Block51Layer0_0155
import PrimeComplete.A118478Certificate.Block51Layer0_0156
import PrimeComplete.A118478Certificate.Block51Layer0_0157
import PrimeComplete.A118478Certificate.Block51Layer0_0158
import PrimeComplete.A118478Certificate.Block51Layer0_0159

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0019 : IndexChecks block51Primes (2^183) block51Pre block51Post 2432 2560 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2432 (2432+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0152
  · exact block51_layer0_0153
  · exact block51_layer0_0154
  · exact block51_layer0_0155
  · exact block51_layer0_0156
  · exact block51_layer0_0157
  · exact block51_layer0_0158
  · exact block51_layer0_0159

end PrimeComplete.A118478Certificate.ThresholdTree
