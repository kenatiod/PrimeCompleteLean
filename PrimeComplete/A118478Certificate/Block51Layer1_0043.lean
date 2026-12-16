import PrimeComplete.A118478Certificate.Block51Layer0_0344
import PrimeComplete.A118478Certificate.Block51Layer0_0345
import PrimeComplete.A118478Certificate.Block51Layer0_0346
import PrimeComplete.A118478Certificate.Block51Layer0_0347
import PrimeComplete.A118478Certificate.Block51Layer0_0348
import PrimeComplete.A118478Certificate.Block51Layer0_0349
import PrimeComplete.A118478Certificate.Block51Layer0_0350
import PrimeComplete.A118478Certificate.Block51Layer0_0351

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0043 : IndexChecks block51Primes (2^183) block51Pre block51Post 5504 5632 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5504 (5504+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0344
  · exact block51_layer0_0345
  · exact block51_layer0_0346
  · exact block51_layer0_0347
  · exact block51_layer0_0348
  · exact block51_layer0_0349
  · exact block51_layer0_0350
  · exact block51_layer0_0351

end PrimeComplete.A118478Certificate.ThresholdTree
