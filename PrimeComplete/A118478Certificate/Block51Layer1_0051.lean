import PrimeComplete.A118478Certificate.Block51Layer0_0408
import PrimeComplete.A118478Certificate.Block51Layer0_0409
import PrimeComplete.A118478Certificate.Block51Layer0_0410
import PrimeComplete.A118478Certificate.Block51Layer0_0411
import PrimeComplete.A118478Certificate.Block51Layer0_0412
import PrimeComplete.A118478Certificate.Block51Layer0_0413
import PrimeComplete.A118478Certificate.Block51Layer0_0414
import PrimeComplete.A118478Certificate.Block51Layer0_0415

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0051 : IndexChecks block51Primes (2^183) block51Pre block51Post 6528 6656 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6528 (6528+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0408
  · exact block51_layer0_0409
  · exact block51_layer0_0410
  · exact block51_layer0_0411
  · exact block51_layer0_0412
  · exact block51_layer0_0413
  · exact block51_layer0_0414
  · exact block51_layer0_0415

end PrimeComplete.A118478Certificate.ThresholdTree
