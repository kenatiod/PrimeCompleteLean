import PrimeComplete.A118478Certificate.Block51Layer0_0312
import PrimeComplete.A118478Certificate.Block51Layer0_0313
import PrimeComplete.A118478Certificate.Block51Layer0_0314
import PrimeComplete.A118478Certificate.Block51Layer0_0315
import PrimeComplete.A118478Certificate.Block51Layer0_0316
import PrimeComplete.A118478Certificate.Block51Layer0_0317
import PrimeComplete.A118478Certificate.Block51Layer0_0318
import PrimeComplete.A118478Certificate.Block51Layer0_0319

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0039 : IndexChecks block51Primes (2^183) block51Pre block51Post 4992 5120 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4992 (4992+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0312
  · exact block51_layer0_0313
  · exact block51_layer0_0314
  · exact block51_layer0_0315
  · exact block51_layer0_0316
  · exact block51_layer0_0317
  · exact block51_layer0_0318
  · exact block51_layer0_0319

end PrimeComplete.A118478Certificate.ThresholdTree
