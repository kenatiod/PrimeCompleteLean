import PrimeComplete.A118478Certificate.Block51Layer0_0464
import PrimeComplete.A118478Certificate.Block51Layer0_0465
import PrimeComplete.A118478Certificate.Block51Layer0_0466
import PrimeComplete.A118478Certificate.Block51Layer0_0467
import PrimeComplete.A118478Certificate.Block51Layer0_0468
import PrimeComplete.A118478Certificate.Block51Layer0_0469
import PrimeComplete.A118478Certificate.Block51Layer0_0470
import PrimeComplete.A118478Certificate.Block51Layer0_0471

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0058 : IndexChecks block51Primes (2^183) block51Pre block51Post 7424 7552 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7424 (7424+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0464
  · exact block51_layer0_0465
  · exact block51_layer0_0466
  · exact block51_layer0_0467
  · exact block51_layer0_0468
  · exact block51_layer0_0469
  · exact block51_layer0_0470
  · exact block51_layer0_0471

end PrimeComplete.A118478Certificate.ThresholdTree
