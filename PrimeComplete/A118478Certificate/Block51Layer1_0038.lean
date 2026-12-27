import PrimeComplete.A118478Certificate.Block51Layer0_0304
import PrimeComplete.A118478Certificate.Block51Layer0_0305
import PrimeComplete.A118478Certificate.Block51Layer0_0306
import PrimeComplete.A118478Certificate.Block51Layer0_0307
import PrimeComplete.A118478Certificate.Block51Layer0_0308
import PrimeComplete.A118478Certificate.Block51Layer0_0309
import PrimeComplete.A118478Certificate.Block51Layer0_0310
import PrimeComplete.A118478Certificate.Block51Layer0_0311

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0038 : IndexChecks block51Primes (2^183) block51Pre block51Post 4864 4992 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4864 (4864+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0304
  · exact block51_layer0_0305
  · exact block51_layer0_0306
  · exact block51_layer0_0307
  · exact block51_layer0_0308
  · exact block51_layer0_0309
  · exact block51_layer0_0310
  · exact block51_layer0_0311

end PrimeComplete.A118478Certificate.ThresholdTree
