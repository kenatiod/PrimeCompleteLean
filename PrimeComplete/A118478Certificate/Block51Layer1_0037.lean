import PrimeComplete.A118478Certificate.Block51Layer0_0296
import PrimeComplete.A118478Certificate.Block51Layer0_0297
import PrimeComplete.A118478Certificate.Block51Layer0_0298
import PrimeComplete.A118478Certificate.Block51Layer0_0299
import PrimeComplete.A118478Certificate.Block51Layer0_0300
import PrimeComplete.A118478Certificate.Block51Layer0_0301
import PrimeComplete.A118478Certificate.Block51Layer0_0302
import PrimeComplete.A118478Certificate.Block51Layer0_0303

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0037 : IndexChecks block51Primes (2^183) block51Pre block51Post 4736 4864 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4736 (4736+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0296
  · exact block51_layer0_0297
  · exact block51_layer0_0298
  · exact block51_layer0_0299
  · exact block51_layer0_0300
  · exact block51_layer0_0301
  · exact block51_layer0_0302
  · exact block51_layer0_0303

end PrimeComplete.A118478Certificate.ThresholdTree
