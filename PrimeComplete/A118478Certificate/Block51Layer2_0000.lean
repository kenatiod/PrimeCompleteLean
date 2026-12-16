import PrimeComplete.A118478Certificate.Block51Layer1_0000
import PrimeComplete.A118478Certificate.Block51Layer1_0001
import PrimeComplete.A118478Certificate.Block51Layer1_0002
import PrimeComplete.A118478Certificate.Block51Layer1_0003
import PrimeComplete.A118478Certificate.Block51Layer1_0004
import PrimeComplete.A118478Certificate.Block51Layer1_0005
import PrimeComplete.A118478Certificate.Block51Layer1_0006
import PrimeComplete.A118478Certificate.Block51Layer1_0007

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer2_0000 : IndexChecks block51Primes (2^183) block51Pre block51Post 0 1024 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 0 (0+8*128)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer1_0000
  · exact block51_layer1_0001
  · exact block51_layer1_0002
  · exact block51_layer1_0003
  · exact block51_layer1_0004
  · exact block51_layer1_0005
  · exact block51_layer1_0006
  · exact block51_layer1_0007

end PrimeComplete.A118478Certificate.ThresholdTree
