import PrimeComplete.A118478Certificate.Block51Layer0_0088
import PrimeComplete.A118478Certificate.Block51Layer0_0089
import PrimeComplete.A118478Certificate.Block51Layer0_0090
import PrimeComplete.A118478Certificate.Block51Layer0_0091
import PrimeComplete.A118478Certificate.Block51Layer0_0092
import PrimeComplete.A118478Certificate.Block51Layer0_0093
import PrimeComplete.A118478Certificate.Block51Layer0_0094
import PrimeComplete.A118478Certificate.Block51Layer0_0095

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0011 : IndexChecks block51Primes (2^183) block51Pre block51Post 1408 1536 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1408 (1408+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0088
  · exact block51_layer0_0089
  · exact block51_layer0_0090
  · exact block51_layer0_0091
  · exact block51_layer0_0092
  · exact block51_layer0_0093
  · exact block51_layer0_0094
  · exact block51_layer0_0095

end PrimeComplete.A118478Certificate.ThresholdTree
