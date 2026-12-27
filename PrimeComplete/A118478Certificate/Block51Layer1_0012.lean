import PrimeComplete.A118478Certificate.Block51Layer0_0096
import PrimeComplete.A118478Certificate.Block51Layer0_0097
import PrimeComplete.A118478Certificate.Block51Layer0_0098
import PrimeComplete.A118478Certificate.Block51Layer0_0099
import PrimeComplete.A118478Certificate.Block51Layer0_0100
import PrimeComplete.A118478Certificate.Block51Layer0_0101
import PrimeComplete.A118478Certificate.Block51Layer0_0102
import PrimeComplete.A118478Certificate.Block51Layer0_0103

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0012 : IndexChecks block51Primes (2^183) block51Pre block51Post 1536 1664 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1536 (1536+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0096
  · exact block51_layer0_0097
  · exact block51_layer0_0098
  · exact block51_layer0_0099
  · exact block51_layer0_0100
  · exact block51_layer0_0101
  · exact block51_layer0_0102
  · exact block51_layer0_0103

end PrimeComplete.A118478Certificate.ThresholdTree
