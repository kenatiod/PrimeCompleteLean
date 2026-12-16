import PrimeComplete.A118478Certificate.Block51Layer0_0448
import PrimeComplete.A118478Certificate.Block51Layer0_0449
import PrimeComplete.A118478Certificate.Block51Layer0_0450
import PrimeComplete.A118478Certificate.Block51Layer0_0451
import PrimeComplete.A118478Certificate.Block51Layer0_0452
import PrimeComplete.A118478Certificate.Block51Layer0_0453
import PrimeComplete.A118478Certificate.Block51Layer0_0454
import PrimeComplete.A118478Certificate.Block51Layer0_0455

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0056 : IndexChecks block51Primes (2^183) block51Pre block51Post 7168 7296 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7168 (7168+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0448
  · exact block51_layer0_0449
  · exact block51_layer0_0450
  · exact block51_layer0_0451
  · exact block51_layer0_0452
  · exact block51_layer0_0453
  · exact block51_layer0_0454
  · exact block51_layer0_0455

end PrimeComplete.A118478Certificate.ThresholdTree
