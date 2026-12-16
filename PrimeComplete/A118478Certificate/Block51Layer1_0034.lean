import PrimeComplete.A118478Certificate.Block51Layer0_0272
import PrimeComplete.A118478Certificate.Block51Layer0_0273
import PrimeComplete.A118478Certificate.Block51Layer0_0274
import PrimeComplete.A118478Certificate.Block51Layer0_0275
import PrimeComplete.A118478Certificate.Block51Layer0_0276
import PrimeComplete.A118478Certificate.Block51Layer0_0277
import PrimeComplete.A118478Certificate.Block51Layer0_0278
import PrimeComplete.A118478Certificate.Block51Layer0_0279

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0034 : IndexChecks block51Primes (2^183) block51Pre block51Post 4352 4480 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4352 (4352+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0272
  · exact block51_layer0_0273
  · exact block51_layer0_0274
  · exact block51_layer0_0275
  · exact block51_layer0_0276
  · exact block51_layer0_0277
  · exact block51_layer0_0278
  · exact block51_layer0_0279

end PrimeComplete.A118478Certificate.ThresholdTree
