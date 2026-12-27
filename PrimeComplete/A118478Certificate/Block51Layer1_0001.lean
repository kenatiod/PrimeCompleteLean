import PrimeComplete.A118478Certificate.Block51Layer0_0008
import PrimeComplete.A118478Certificate.Block51Layer0_0009
import PrimeComplete.A118478Certificate.Block51Layer0_0010
import PrimeComplete.A118478Certificate.Block51Layer0_0011
import PrimeComplete.A118478Certificate.Block51Layer0_0012
import PrimeComplete.A118478Certificate.Block51Layer0_0013
import PrimeComplete.A118478Certificate.Block51Layer0_0014
import PrimeComplete.A118478Certificate.Block51Layer0_0015

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0001 : IndexChecks block51Primes (2^183) block51Pre block51Post 128 256 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 128 (128+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0008
  · exact block51_layer0_0009
  · exact block51_layer0_0010
  · exact block51_layer0_0011
  · exact block51_layer0_0012
  · exact block51_layer0_0013
  · exact block51_layer0_0014
  · exact block51_layer0_0015

end PrimeComplete.A118478Certificate.ThresholdTree
