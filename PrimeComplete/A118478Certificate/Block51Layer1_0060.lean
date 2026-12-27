import PrimeComplete.A118478Certificate.Block51Layer0_0480
import PrimeComplete.A118478Certificate.Block51Layer0_0481
import PrimeComplete.A118478Certificate.Block51Layer0_0482
import PrimeComplete.A118478Certificate.Block51Layer0_0483
import PrimeComplete.A118478Certificate.Block51Layer0_0484
import PrimeComplete.A118478Certificate.Block51Layer0_0485
import PrimeComplete.A118478Certificate.Block51Layer0_0486
import PrimeComplete.A118478Certificate.Block51Layer0_0487

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0060 : IndexChecks block51Primes (2^183) block51Pre block51Post 7680 7808 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7680 (7680+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0480
  · exact block51_layer0_0481
  · exact block51_layer0_0482
  · exact block51_layer0_0483
  · exact block51_layer0_0484
  · exact block51_layer0_0485
  · exact block51_layer0_0486
  · exact block51_layer0_0487

end PrimeComplete.A118478Certificate.ThresholdTree
