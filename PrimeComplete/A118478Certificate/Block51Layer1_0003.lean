import PrimeComplete.A118478Certificate.Block51Layer0_0024
import PrimeComplete.A118478Certificate.Block51Layer0_0025
import PrimeComplete.A118478Certificate.Block51Layer0_0026
import PrimeComplete.A118478Certificate.Block51Layer0_0027
import PrimeComplete.A118478Certificate.Block51Layer0_0028
import PrimeComplete.A118478Certificate.Block51Layer0_0029
import PrimeComplete.A118478Certificate.Block51Layer0_0030
import PrimeComplete.A118478Certificate.Block51Layer0_0031

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0003 : IndexChecks block51Primes (2^183) block51Pre block51Post 384 512 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 384 (384+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0024
  · exact block51_layer0_0025
  · exact block51_layer0_0026
  · exact block51_layer0_0027
  · exact block51_layer0_0028
  · exact block51_layer0_0029
  · exact block51_layer0_0030
  · exact block51_layer0_0031

end PrimeComplete.A118478Certificate.ThresholdTree
