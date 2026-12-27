import PrimeComplete.A118478Certificate.Block51Layer0_0392
import PrimeComplete.A118478Certificate.Block51Layer0_0393
import PrimeComplete.A118478Certificate.Block51Layer0_0394
import PrimeComplete.A118478Certificate.Block51Layer0_0395
import PrimeComplete.A118478Certificate.Block51Layer0_0396
import PrimeComplete.A118478Certificate.Block51Layer0_0397
import PrimeComplete.A118478Certificate.Block51Layer0_0398
import PrimeComplete.A118478Certificate.Block51Layer0_0399

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0049 : IndexChecks block51Primes (2^183) block51Pre block51Post 6272 6400 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6272 (6272+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0392
  · exact block51_layer0_0393
  · exact block51_layer0_0394
  · exact block51_layer0_0395
  · exact block51_layer0_0396
  · exact block51_layer0_0397
  · exact block51_layer0_0398
  · exact block51_layer0_0399

end PrimeComplete.A118478Certificate.ThresholdTree
