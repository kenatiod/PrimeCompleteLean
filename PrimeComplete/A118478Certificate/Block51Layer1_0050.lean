import PrimeComplete.A118478Certificate.Block51Layer0_0400
import PrimeComplete.A118478Certificate.Block51Layer0_0401
import PrimeComplete.A118478Certificate.Block51Layer0_0402
import PrimeComplete.A118478Certificate.Block51Layer0_0403
import PrimeComplete.A118478Certificate.Block51Layer0_0404
import PrimeComplete.A118478Certificate.Block51Layer0_0405
import PrimeComplete.A118478Certificate.Block51Layer0_0406
import PrimeComplete.A118478Certificate.Block51Layer0_0407

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0050 : IndexChecks block51Primes (2^183) block51Pre block51Post 6400 6528 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6400 (6400+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0400
  · exact block51_layer0_0401
  · exact block51_layer0_0402
  · exact block51_layer0_0403
  · exact block51_layer0_0404
  · exact block51_layer0_0405
  · exact block51_layer0_0406
  · exact block51_layer0_0407

end PrimeComplete.A118478Certificate.ThresholdTree
