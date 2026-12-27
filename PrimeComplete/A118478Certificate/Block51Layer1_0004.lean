import PrimeComplete.A118478Certificate.Block51Layer0_0032
import PrimeComplete.A118478Certificate.Block51Layer0_0033
import PrimeComplete.A118478Certificate.Block51Layer0_0034
import PrimeComplete.A118478Certificate.Block51Layer0_0035
import PrimeComplete.A118478Certificate.Block51Layer0_0036
import PrimeComplete.A118478Certificate.Block51Layer0_0037
import PrimeComplete.A118478Certificate.Block51Layer0_0038
import PrimeComplete.A118478Certificate.Block51Layer0_0039

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0004 : IndexChecks block51Primes (2^183) block51Pre block51Post 512 640 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 512 (512+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0032
  · exact block51_layer0_0033
  · exact block51_layer0_0034
  · exact block51_layer0_0035
  · exact block51_layer0_0036
  · exact block51_layer0_0037
  · exact block51_layer0_0038
  · exact block51_layer0_0039

end PrimeComplete.A118478Certificate.ThresholdTree
