import PrimeComplete.A118478Certificate.Block51Layer0_0104
import PrimeComplete.A118478Certificate.Block51Layer0_0105
import PrimeComplete.A118478Certificate.Block51Layer0_0106
import PrimeComplete.A118478Certificate.Block51Layer0_0107
import PrimeComplete.A118478Certificate.Block51Layer0_0108
import PrimeComplete.A118478Certificate.Block51Layer0_0109
import PrimeComplete.A118478Certificate.Block51Layer0_0110
import PrimeComplete.A118478Certificate.Block51Layer0_0111

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0013 : IndexChecks block51Primes (2^183) block51Pre block51Post 1664 1792 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1664 (1664+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0104
  · exact block51_layer0_0105
  · exact block51_layer0_0106
  · exact block51_layer0_0107
  · exact block51_layer0_0108
  · exact block51_layer0_0109
  · exact block51_layer0_0110
  · exact block51_layer0_0111

end PrimeComplete.A118478Certificate.ThresholdTree
