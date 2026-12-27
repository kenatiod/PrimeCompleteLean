import PrimeComplete.A118478Certificate.Block51Layer0_0200
import PrimeComplete.A118478Certificate.Block51Layer0_0201
import PrimeComplete.A118478Certificate.Block51Layer0_0202
import PrimeComplete.A118478Certificate.Block51Layer0_0203
import PrimeComplete.A118478Certificate.Block51Layer0_0204
import PrimeComplete.A118478Certificate.Block51Layer0_0205
import PrimeComplete.A118478Certificate.Block51Layer0_0206
import PrimeComplete.A118478Certificate.Block51Layer0_0207

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0025 : IndexChecks block51Primes (2^183) block51Pre block51Post 3200 3328 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3200 (3200+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0200
  · exact block51_layer0_0201
  · exact block51_layer0_0202
  · exact block51_layer0_0203
  · exact block51_layer0_0204
  · exact block51_layer0_0205
  · exact block51_layer0_0206
  · exact block51_layer0_0207

end PrimeComplete.A118478Certificate.ThresholdTree
