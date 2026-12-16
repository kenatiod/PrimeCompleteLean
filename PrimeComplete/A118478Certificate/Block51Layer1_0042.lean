import PrimeComplete.A118478Certificate.Block51Layer0_0336
import PrimeComplete.A118478Certificate.Block51Layer0_0337
import PrimeComplete.A118478Certificate.Block51Layer0_0338
import PrimeComplete.A118478Certificate.Block51Layer0_0339
import PrimeComplete.A118478Certificate.Block51Layer0_0340
import PrimeComplete.A118478Certificate.Block51Layer0_0341
import PrimeComplete.A118478Certificate.Block51Layer0_0342
import PrimeComplete.A118478Certificate.Block51Layer0_0343

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0042 : IndexChecks block51Primes (2^183) block51Pre block51Post 5376 5504 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5376 (5376+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0336
  · exact block51_layer0_0337
  · exact block51_layer0_0338
  · exact block51_layer0_0339
  · exact block51_layer0_0340
  · exact block51_layer0_0341
  · exact block51_layer0_0342
  · exact block51_layer0_0343

end PrimeComplete.A118478Certificate.ThresholdTree
