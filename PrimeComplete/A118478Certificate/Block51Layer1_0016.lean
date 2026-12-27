import PrimeComplete.A118478Certificate.Block51Layer0_0128
import PrimeComplete.A118478Certificate.Block51Layer0_0129
import PrimeComplete.A118478Certificate.Block51Layer0_0130
import PrimeComplete.A118478Certificate.Block51Layer0_0131
import PrimeComplete.A118478Certificate.Block51Layer0_0132
import PrimeComplete.A118478Certificate.Block51Layer0_0133
import PrimeComplete.A118478Certificate.Block51Layer0_0134
import PrimeComplete.A118478Certificate.Block51Layer0_0135

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0016 : IndexChecks block51Primes (2^183) block51Pre block51Post 2048 2176 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2048 (2048+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0128
  · exact block51_layer0_0129
  · exact block51_layer0_0130
  · exact block51_layer0_0131
  · exact block51_layer0_0132
  · exact block51_layer0_0133
  · exact block51_layer0_0134
  · exact block51_layer0_0135

end PrimeComplete.A118478Certificate.ThresholdTree
