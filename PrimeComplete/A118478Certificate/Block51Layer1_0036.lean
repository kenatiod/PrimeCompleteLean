import PrimeComplete.A118478Certificate.Block51Layer0_0288
import PrimeComplete.A118478Certificate.Block51Layer0_0289
import PrimeComplete.A118478Certificate.Block51Layer0_0290
import PrimeComplete.A118478Certificate.Block51Layer0_0291
import PrimeComplete.A118478Certificate.Block51Layer0_0292
import PrimeComplete.A118478Certificate.Block51Layer0_0293
import PrimeComplete.A118478Certificate.Block51Layer0_0294
import PrimeComplete.A118478Certificate.Block51Layer0_0295

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0036 : IndexChecks block51Primes (2^183) block51Pre block51Post 4608 4736 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4608 (4608+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0288
  · exact block51_layer0_0289
  · exact block51_layer0_0290
  · exact block51_layer0_0291
  · exact block51_layer0_0292
  · exact block51_layer0_0293
  · exact block51_layer0_0294
  · exact block51_layer0_0295

end PrimeComplete.A118478Certificate.ThresholdTree
