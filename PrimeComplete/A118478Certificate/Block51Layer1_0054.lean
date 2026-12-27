import PrimeComplete.A118478Certificate.Block51Layer0_0432
import PrimeComplete.A118478Certificate.Block51Layer0_0433
import PrimeComplete.A118478Certificate.Block51Layer0_0434
import PrimeComplete.A118478Certificate.Block51Layer0_0435
import PrimeComplete.A118478Certificate.Block51Layer0_0436
import PrimeComplete.A118478Certificate.Block51Layer0_0437
import PrimeComplete.A118478Certificate.Block51Layer0_0438
import PrimeComplete.A118478Certificate.Block51Layer0_0439

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0054 : IndexChecks block51Primes (2^183) block51Pre block51Post 6912 7040 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6912 (6912+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0432
  · exact block51_layer0_0433
  · exact block51_layer0_0434
  · exact block51_layer0_0435
  · exact block51_layer0_0436
  · exact block51_layer0_0437
  · exact block51_layer0_0438
  · exact block51_layer0_0439

end PrimeComplete.A118478Certificate.ThresholdTree
