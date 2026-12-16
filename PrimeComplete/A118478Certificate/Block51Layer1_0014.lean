import PrimeComplete.A118478Certificate.Block51Layer0_0112
import PrimeComplete.A118478Certificate.Block51Layer0_0113
import PrimeComplete.A118478Certificate.Block51Layer0_0114
import PrimeComplete.A118478Certificate.Block51Layer0_0115
import PrimeComplete.A118478Certificate.Block51Layer0_0116
import PrimeComplete.A118478Certificate.Block51Layer0_0117
import PrimeComplete.A118478Certificate.Block51Layer0_0118
import PrimeComplete.A118478Certificate.Block51Layer0_0119

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0014 : IndexChecks block51Primes (2^183) block51Pre block51Post 1792 1920 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1792 (1792+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0112
  · exact block51_layer0_0113
  · exact block51_layer0_0114
  · exact block51_layer0_0115
  · exact block51_layer0_0116
  · exact block51_layer0_0117
  · exact block51_layer0_0118
  · exact block51_layer0_0119

end PrimeComplete.A118478Certificate.ThresholdTree
