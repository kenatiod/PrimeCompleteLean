import PrimeComplete.A118478Certificate.Block51Layer0_0472
import PrimeComplete.A118478Certificate.Block51Layer0_0473
import PrimeComplete.A118478Certificate.Block51Layer0_0474
import PrimeComplete.A118478Certificate.Block51Layer0_0475
import PrimeComplete.A118478Certificate.Block51Layer0_0476
import PrimeComplete.A118478Certificate.Block51Layer0_0477
import PrimeComplete.A118478Certificate.Block51Layer0_0478
import PrimeComplete.A118478Certificate.Block51Layer0_0479

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0059 : IndexChecks block51Primes (2^183) block51Pre block51Post 7552 7680 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7552 (7552+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0472
  · exact block51_layer0_0473
  · exact block51_layer0_0474
  · exact block51_layer0_0475
  · exact block51_layer0_0476
  · exact block51_layer0_0477
  · exact block51_layer0_0478
  · exact block51_layer0_0479

end PrimeComplete.A118478Certificate.ThresholdTree
