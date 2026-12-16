import PrimeComplete.A118478Certificate.Block51Layer0_0192
import PrimeComplete.A118478Certificate.Block51Layer0_0193
import PrimeComplete.A118478Certificate.Block51Layer0_0194
import PrimeComplete.A118478Certificate.Block51Layer0_0195
import PrimeComplete.A118478Certificate.Block51Layer0_0196
import PrimeComplete.A118478Certificate.Block51Layer0_0197
import PrimeComplete.A118478Certificate.Block51Layer0_0198
import PrimeComplete.A118478Certificate.Block51Layer0_0199

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0024 : IndexChecks block51Primes (2^183) block51Pre block51Post 3072 3200 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3072 (3072+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0192
  · exact block51_layer0_0193
  · exact block51_layer0_0194
  · exact block51_layer0_0195
  · exact block51_layer0_0196
  · exact block51_layer0_0197
  · exact block51_layer0_0198
  · exact block51_layer0_0199

end PrimeComplete.A118478Certificate.ThresholdTree
