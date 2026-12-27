import PrimeComplete.A118478Certificate.Block51Layer0_0216
import PrimeComplete.A118478Certificate.Block51Layer0_0217
import PrimeComplete.A118478Certificate.Block51Layer0_0218
import PrimeComplete.A118478Certificate.Block51Layer0_0219
import PrimeComplete.A118478Certificate.Block51Layer0_0220
import PrimeComplete.A118478Certificate.Block51Layer0_0221
import PrimeComplete.A118478Certificate.Block51Layer0_0222
import PrimeComplete.A118478Certificate.Block51Layer0_0223

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0027 : IndexChecks block51Primes (2^183) block51Pre block51Post 3456 3584 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3456 (3456+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0216
  · exact block51_layer0_0217
  · exact block51_layer0_0218
  · exact block51_layer0_0219
  · exact block51_layer0_0220
  · exact block51_layer0_0221
  · exact block51_layer0_0222
  · exact block51_layer0_0223

end PrimeComplete.A118478Certificate.ThresholdTree
