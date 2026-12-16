import PrimeComplete.A118478Certificate.Block51Layer1_0040
import PrimeComplete.A118478Certificate.Block51Layer1_0041
import PrimeComplete.A118478Certificate.Block51Layer1_0042
import PrimeComplete.A118478Certificate.Block51Layer1_0043
import PrimeComplete.A118478Certificate.Block51Layer1_0044
import PrimeComplete.A118478Certificate.Block51Layer1_0045
import PrimeComplete.A118478Certificate.Block51Layer1_0046
import PrimeComplete.A118478Certificate.Block51Layer1_0047

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer2_0005 : IndexChecks block51Primes (2^183) block51Pre block51Post 5120 6144 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5120 (5120+8*128)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer1_0040
  · exact block51_layer1_0041
  · exact block51_layer1_0042
  · exact block51_layer1_0043
  · exact block51_layer1_0044
  · exact block51_layer1_0045
  · exact block51_layer1_0046
  · exact block51_layer1_0047

end PrimeComplete.A118478Certificate.ThresholdTree
