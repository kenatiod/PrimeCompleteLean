import PrimeComplete.A118478Certificate.Block51Layer0_0264
import PrimeComplete.A118478Certificate.Block51Layer0_0265
import PrimeComplete.A118478Certificate.Block51Layer0_0266
import PrimeComplete.A118478Certificate.Block51Layer0_0267
import PrimeComplete.A118478Certificate.Block51Layer0_0268
import PrimeComplete.A118478Certificate.Block51Layer0_0269
import PrimeComplete.A118478Certificate.Block51Layer0_0270
import PrimeComplete.A118478Certificate.Block51Layer0_0271

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0033 : IndexChecks block51Primes (2^183) block51Pre block51Post 4224 4352 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4224 (4224+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0264
  · exact block51_layer0_0265
  · exact block51_layer0_0266
  · exact block51_layer0_0267
  · exact block51_layer0_0268
  · exact block51_layer0_0269
  · exact block51_layer0_0270
  · exact block51_layer0_0271

end PrimeComplete.A118478Certificate.ThresholdTree
