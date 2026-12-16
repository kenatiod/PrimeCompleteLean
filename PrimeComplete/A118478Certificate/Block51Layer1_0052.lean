import PrimeComplete.A118478Certificate.Block51Layer0_0416
import PrimeComplete.A118478Certificate.Block51Layer0_0417
import PrimeComplete.A118478Certificate.Block51Layer0_0418
import PrimeComplete.A118478Certificate.Block51Layer0_0419
import PrimeComplete.A118478Certificate.Block51Layer0_0420
import PrimeComplete.A118478Certificate.Block51Layer0_0421
import PrimeComplete.A118478Certificate.Block51Layer0_0422
import PrimeComplete.A118478Certificate.Block51Layer0_0423

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0052 : IndexChecks block51Primes (2^183) block51Pre block51Post 6656 6784 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6656 (6656+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0416
  · exact block51_layer0_0417
  · exact block51_layer0_0418
  · exact block51_layer0_0419
  · exact block51_layer0_0420
  · exact block51_layer0_0421
  · exact block51_layer0_0422
  · exact block51_layer0_0423

end PrimeComplete.A118478Certificate.ThresholdTree
