import PrimeComplete.A118478Certificate.Block51Layer0_0248
import PrimeComplete.A118478Certificate.Block51Layer0_0249
import PrimeComplete.A118478Certificate.Block51Layer0_0250
import PrimeComplete.A118478Certificate.Block51Layer0_0251
import PrimeComplete.A118478Certificate.Block51Layer0_0252
import PrimeComplete.A118478Certificate.Block51Layer0_0253
import PrimeComplete.A118478Certificate.Block51Layer0_0254
import PrimeComplete.A118478Certificate.Block51Layer0_0255

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0031 : IndexChecks block51Primes (2^183) block51Pre block51Post 3968 4096 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3968 (3968+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0248
  · exact block51_layer0_0249
  · exact block51_layer0_0250
  · exact block51_layer0_0251
  · exact block51_layer0_0252
  · exact block51_layer0_0253
  · exact block51_layer0_0254
  · exact block51_layer0_0255

end PrimeComplete.A118478Certificate.ThresholdTree
