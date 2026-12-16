import PrimeComplete.A118478Certificate.Block51Layer0_0352
import PrimeComplete.A118478Certificate.Block51Layer0_0353
import PrimeComplete.A118478Certificate.Block51Layer0_0354
import PrimeComplete.A118478Certificate.Block51Layer0_0355
import PrimeComplete.A118478Certificate.Block51Layer0_0356
import PrimeComplete.A118478Certificate.Block51Layer0_0357
import PrimeComplete.A118478Certificate.Block51Layer0_0358
import PrimeComplete.A118478Certificate.Block51Layer0_0359

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0044 : IndexChecks block51Primes (2^183) block51Pre block51Post 5632 5760 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5632 (5632+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0352
  · exact block51_layer0_0353
  · exact block51_layer0_0354
  · exact block51_layer0_0355
  · exact block51_layer0_0356
  · exact block51_layer0_0357
  · exact block51_layer0_0358
  · exact block51_layer0_0359

end PrimeComplete.A118478Certificate.ThresholdTree
