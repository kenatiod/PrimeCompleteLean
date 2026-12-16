import PrimeComplete.A118478Certificate.Block51Layer0_0320
import PrimeComplete.A118478Certificate.Block51Layer0_0321
import PrimeComplete.A118478Certificate.Block51Layer0_0322
import PrimeComplete.A118478Certificate.Block51Layer0_0323
import PrimeComplete.A118478Certificate.Block51Layer0_0324
import PrimeComplete.A118478Certificate.Block51Layer0_0325
import PrimeComplete.A118478Certificate.Block51Layer0_0326
import PrimeComplete.A118478Certificate.Block51Layer0_0327

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0040 : IndexChecks block51Primes (2^183) block51Pre block51Post 5120 5248 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5120 (5120+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0320
  · exact block51_layer0_0321
  · exact block51_layer0_0322
  · exact block51_layer0_0323
  · exact block51_layer0_0324
  · exact block51_layer0_0325
  · exact block51_layer0_0326
  · exact block51_layer0_0327

end PrimeComplete.A118478Certificate.ThresholdTree
