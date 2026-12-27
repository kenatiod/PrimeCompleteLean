import PrimeComplete.A118478Certificate.Block51Layer0_0440
import PrimeComplete.A118478Certificate.Block51Layer0_0441
import PrimeComplete.A118478Certificate.Block51Layer0_0442
import PrimeComplete.A118478Certificate.Block51Layer0_0443
import PrimeComplete.A118478Certificate.Block51Layer0_0444
import PrimeComplete.A118478Certificate.Block51Layer0_0445
import PrimeComplete.A118478Certificate.Block51Layer0_0446
import PrimeComplete.A118478Certificate.Block51Layer0_0447

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0055 : IndexChecks block51Primes (2^183) block51Pre block51Post 7040 7168 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7040 (7040+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0440
  · exact block51_layer0_0441
  · exact block51_layer0_0442
  · exact block51_layer0_0443
  · exact block51_layer0_0444
  · exact block51_layer0_0445
  · exact block51_layer0_0446
  · exact block51_layer0_0447

end PrimeComplete.A118478Certificate.ThresholdTree
