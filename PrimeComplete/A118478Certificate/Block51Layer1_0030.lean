import PrimeComplete.A118478Certificate.Block51Layer0_0240
import PrimeComplete.A118478Certificate.Block51Layer0_0241
import PrimeComplete.A118478Certificate.Block51Layer0_0242
import PrimeComplete.A118478Certificate.Block51Layer0_0243
import PrimeComplete.A118478Certificate.Block51Layer0_0244
import PrimeComplete.A118478Certificate.Block51Layer0_0245
import PrimeComplete.A118478Certificate.Block51Layer0_0246
import PrimeComplete.A118478Certificate.Block51Layer0_0247

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0030 : IndexChecks block51Primes (2^183) block51Pre block51Post 3840 3968 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3840 (3840+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0240
  · exact block51_layer0_0241
  · exact block51_layer0_0242
  · exact block51_layer0_0243
  · exact block51_layer0_0244
  · exact block51_layer0_0245
  · exact block51_layer0_0246
  · exact block51_layer0_0247

end PrimeComplete.A118478Certificate.ThresholdTree
