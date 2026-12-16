import PrimeComplete.A118478Certificate.Block51Layer0_0056
import PrimeComplete.A118478Certificate.Block51Layer0_0057
import PrimeComplete.A118478Certificate.Block51Layer0_0058
import PrimeComplete.A118478Certificate.Block51Layer0_0059
import PrimeComplete.A118478Certificate.Block51Layer0_0060
import PrimeComplete.A118478Certificate.Block51Layer0_0061
import PrimeComplete.A118478Certificate.Block51Layer0_0062
import PrimeComplete.A118478Certificate.Block51Layer0_0063

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0007 : IndexChecks block51Primes (2^183) block51Pre block51Post 896 1024 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 896 (896+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0056
  · exact block51_layer0_0057
  · exact block51_layer0_0058
  · exact block51_layer0_0059
  · exact block51_layer0_0060
  · exact block51_layer0_0061
  · exact block51_layer0_0062
  · exact block51_layer0_0063

end PrimeComplete.A118478Certificate.ThresholdTree
