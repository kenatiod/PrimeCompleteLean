import PrimeComplete.A118478Certificate.Block51Layer1_0048
import PrimeComplete.A118478Certificate.Block51Layer1_0049
import PrimeComplete.A118478Certificate.Block51Layer1_0050
import PrimeComplete.A118478Certificate.Block51Layer1_0051
import PrimeComplete.A118478Certificate.Block51Layer1_0052
import PrimeComplete.A118478Certificate.Block51Layer1_0053
import PrimeComplete.A118478Certificate.Block51Layer1_0054
import PrimeComplete.A118478Certificate.Block51Layer1_0055

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer2_0006 : IndexChecks block51Primes (2^183) block51Pre block51Post 6144 7168 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6144 (6144+8*128)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer1_0048
  · exact block51_layer1_0049
  · exact block51_layer1_0050
  · exact block51_layer1_0051
  · exact block51_layer1_0052
  · exact block51_layer1_0053
  · exact block51_layer1_0054
  · exact block51_layer1_0055

end PrimeComplete.A118478Certificate.ThresholdTree
