import PrimeComplete.A118478Certificate.Block51Layer0_0208
import PrimeComplete.A118478Certificate.Block51Layer0_0209
import PrimeComplete.A118478Certificate.Block51Layer0_0210
import PrimeComplete.A118478Certificate.Block51Layer0_0211
import PrimeComplete.A118478Certificate.Block51Layer0_0212
import PrimeComplete.A118478Certificate.Block51Layer0_0213
import PrimeComplete.A118478Certificate.Block51Layer0_0214
import PrimeComplete.A118478Certificate.Block51Layer0_0215

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0026 : IndexChecks block51Primes (2^183) block51Pre block51Post 3328 3456 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3328 (3328+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0208
  · exact block51_layer0_0209
  · exact block51_layer0_0210
  · exact block51_layer0_0211
  · exact block51_layer0_0212
  · exact block51_layer0_0213
  · exact block51_layer0_0214
  · exact block51_layer0_0215

end PrimeComplete.A118478Certificate.ThresholdTree
