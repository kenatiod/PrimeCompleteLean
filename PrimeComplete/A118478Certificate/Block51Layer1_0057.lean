import PrimeComplete.A118478Certificate.Block51Layer0_0456
import PrimeComplete.A118478Certificate.Block51Layer0_0457
import PrimeComplete.A118478Certificate.Block51Layer0_0458
import PrimeComplete.A118478Certificate.Block51Layer0_0459
import PrimeComplete.A118478Certificate.Block51Layer0_0460
import PrimeComplete.A118478Certificate.Block51Layer0_0461
import PrimeComplete.A118478Certificate.Block51Layer0_0462
import PrimeComplete.A118478Certificate.Block51Layer0_0463

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0057 : IndexChecks block51Primes (2^183) block51Pre block51Post 7296 7424 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7296 (7296+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0456
  · exact block51_layer0_0457
  · exact block51_layer0_0458
  · exact block51_layer0_0459
  · exact block51_layer0_0460
  · exact block51_layer0_0461
  · exact block51_layer0_0462
  · exact block51_layer0_0463

end PrimeComplete.A118478Certificate.ThresholdTree
