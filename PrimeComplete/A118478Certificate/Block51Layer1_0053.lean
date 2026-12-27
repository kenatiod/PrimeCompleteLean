import PrimeComplete.A118478Certificate.Block51Layer0_0424
import PrimeComplete.A118478Certificate.Block51Layer0_0425
import PrimeComplete.A118478Certificate.Block51Layer0_0426
import PrimeComplete.A118478Certificate.Block51Layer0_0427
import PrimeComplete.A118478Certificate.Block51Layer0_0428
import PrimeComplete.A118478Certificate.Block51Layer0_0429
import PrimeComplete.A118478Certificate.Block51Layer0_0430
import PrimeComplete.A118478Certificate.Block51Layer0_0431

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0053 : IndexChecks block51Primes (2^183) block51Pre block51Post 6784 6912 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6784 (6784+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0424
  · exact block51_layer0_0425
  · exact block51_layer0_0426
  · exact block51_layer0_0427
  · exact block51_layer0_0428
  · exact block51_layer0_0429
  · exact block51_layer0_0430
  · exact block51_layer0_0431

end PrimeComplete.A118478Certificate.ThresholdTree
