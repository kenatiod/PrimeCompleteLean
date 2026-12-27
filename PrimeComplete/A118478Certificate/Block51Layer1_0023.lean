import PrimeComplete.A118478Certificate.Block51Layer0_0184
import PrimeComplete.A118478Certificate.Block51Layer0_0185
import PrimeComplete.A118478Certificate.Block51Layer0_0186
import PrimeComplete.A118478Certificate.Block51Layer0_0187
import PrimeComplete.A118478Certificate.Block51Layer0_0188
import PrimeComplete.A118478Certificate.Block51Layer0_0189
import PrimeComplete.A118478Certificate.Block51Layer0_0190
import PrimeComplete.A118478Certificate.Block51Layer0_0191

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0023 : IndexChecks block51Primes (2^183) block51Pre block51Post 2944 3072 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2944 (2944+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0184
  · exact block51_layer0_0185
  · exact block51_layer0_0186
  · exact block51_layer0_0187
  · exact block51_layer0_0188
  · exact block51_layer0_0189
  · exact block51_layer0_0190
  · exact block51_layer0_0191

end PrimeComplete.A118478Certificate.ThresholdTree
