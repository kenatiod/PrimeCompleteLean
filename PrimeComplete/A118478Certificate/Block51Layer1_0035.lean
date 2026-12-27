import PrimeComplete.A118478Certificate.Block51Layer0_0280
import PrimeComplete.A118478Certificate.Block51Layer0_0281
import PrimeComplete.A118478Certificate.Block51Layer0_0282
import PrimeComplete.A118478Certificate.Block51Layer0_0283
import PrimeComplete.A118478Certificate.Block51Layer0_0284
import PrimeComplete.A118478Certificate.Block51Layer0_0285
import PrimeComplete.A118478Certificate.Block51Layer0_0286
import PrimeComplete.A118478Certificate.Block51Layer0_0287

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0035 : IndexChecks block51Primes (2^183) block51Pre block51Post 4480 4608 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4480 (4480+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0280
  · exact block51_layer0_0281
  · exact block51_layer0_0282
  · exact block51_layer0_0283
  · exact block51_layer0_0284
  · exact block51_layer0_0285
  · exact block51_layer0_0286
  · exact block51_layer0_0287

end PrimeComplete.A118478Certificate.ThresholdTree
