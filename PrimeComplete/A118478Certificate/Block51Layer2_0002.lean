import PrimeComplete.A118478Certificate.Block51Layer1_0016
import PrimeComplete.A118478Certificate.Block51Layer1_0017
import PrimeComplete.A118478Certificate.Block51Layer1_0018
import PrimeComplete.A118478Certificate.Block51Layer1_0019
import PrimeComplete.A118478Certificate.Block51Layer1_0020
import PrimeComplete.A118478Certificate.Block51Layer1_0021
import PrimeComplete.A118478Certificate.Block51Layer1_0022
import PrimeComplete.A118478Certificate.Block51Layer1_0023

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer2_0002 : IndexChecks block51Primes (2^183) block51Pre block51Post 2048 3072 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2048 (2048+8*128)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer1_0016
  · exact block51_layer1_0017
  · exact block51_layer1_0018
  · exact block51_layer1_0019
  · exact block51_layer1_0020
  · exact block51_layer1_0021
  · exact block51_layer1_0022
  · exact block51_layer1_0023

end PrimeComplete.A118478Certificate.ThresholdTree
