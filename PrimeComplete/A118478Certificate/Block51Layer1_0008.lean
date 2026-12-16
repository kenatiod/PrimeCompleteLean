import PrimeComplete.A118478Certificate.Block51Layer0_0064
import PrimeComplete.A118478Certificate.Block51Layer0_0065
import PrimeComplete.A118478Certificate.Block51Layer0_0066
import PrimeComplete.A118478Certificate.Block51Layer0_0067
import PrimeComplete.A118478Certificate.Block51Layer0_0068
import PrimeComplete.A118478Certificate.Block51Layer0_0069
import PrimeComplete.A118478Certificate.Block51Layer0_0070
import PrimeComplete.A118478Certificate.Block51Layer0_0071

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0008 : IndexChecks block51Primes (2^183) block51Pre block51Post 1024 1152 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1024 (1024+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0064
  · exact block51_layer0_0065
  · exact block51_layer0_0066
  · exact block51_layer0_0067
  · exact block51_layer0_0068
  · exact block51_layer0_0069
  · exact block51_layer0_0070
  · exact block51_layer0_0071

end PrimeComplete.A118478Certificate.ThresholdTree
