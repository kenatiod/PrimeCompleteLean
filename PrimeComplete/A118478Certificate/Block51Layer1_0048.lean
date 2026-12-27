import PrimeComplete.A118478Certificate.Block51Layer0_0384
import PrimeComplete.A118478Certificate.Block51Layer0_0385
import PrimeComplete.A118478Certificate.Block51Layer0_0386
import PrimeComplete.A118478Certificate.Block51Layer0_0387
import PrimeComplete.A118478Certificate.Block51Layer0_0388
import PrimeComplete.A118478Certificate.Block51Layer0_0389
import PrimeComplete.A118478Certificate.Block51Layer0_0390
import PrimeComplete.A118478Certificate.Block51Layer0_0391

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0048 : IndexChecks block51Primes (2^183) block51Pre block51Post 6144 6272 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6144 (6144+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0384
  · exact block51_layer0_0385
  · exact block51_layer0_0386
  · exact block51_layer0_0387
  · exact block51_layer0_0388
  · exact block51_layer0_0389
  · exact block51_layer0_0390
  · exact block51_layer0_0391

end PrimeComplete.A118478Certificate.ThresholdTree
