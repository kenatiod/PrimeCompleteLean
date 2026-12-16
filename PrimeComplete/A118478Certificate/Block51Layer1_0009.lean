import PrimeComplete.A118478Certificate.Block51Layer0_0072
import PrimeComplete.A118478Certificate.Block51Layer0_0073
import PrimeComplete.A118478Certificate.Block51Layer0_0074
import PrimeComplete.A118478Certificate.Block51Layer0_0075
import PrimeComplete.A118478Certificate.Block51Layer0_0076
import PrimeComplete.A118478Certificate.Block51Layer0_0077
import PrimeComplete.A118478Certificate.Block51Layer0_0078
import PrimeComplete.A118478Certificate.Block51Layer0_0079

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0009 : IndexChecks block51Primes (2^183) block51Pre block51Post 1152 1280 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1152 (1152+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0072
  · exact block51_layer0_0073
  · exact block51_layer0_0074
  · exact block51_layer0_0075
  · exact block51_layer0_0076
  · exact block51_layer0_0077
  · exact block51_layer0_0078
  · exact block51_layer0_0079

end PrimeComplete.A118478Certificate.ThresholdTree
