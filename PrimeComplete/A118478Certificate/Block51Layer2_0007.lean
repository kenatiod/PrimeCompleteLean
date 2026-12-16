import PrimeComplete.A118478Certificate.Block51Layer1_0056
import PrimeComplete.A118478Certificate.Block51Layer1_0057
import PrimeComplete.A118478Certificate.Block51Layer1_0058
import PrimeComplete.A118478Certificate.Block51Layer1_0059
import PrimeComplete.A118478Certificate.Block51Layer1_0060
import PrimeComplete.A118478Certificate.Block51Layer1_0061
import PrimeComplete.A118478Certificate.Block51Layer1_0062
import PrimeComplete.A118478Certificate.Block51Layer1_0063

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer2_0007 : IndexChecks block51Primes (2^183) block51Pre block51Post 7168 8192 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7168 (7168+8*128)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer1_0056
  · exact block51_layer1_0057
  · exact block51_layer1_0058
  · exact block51_layer1_0059
  · exact block51_layer1_0060
  · exact block51_layer1_0061
  · exact block51_layer1_0062
  · exact block51_layer1_0063

end PrimeComplete.A118478Certificate.ThresholdTree
