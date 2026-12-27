import PrimeComplete.A118478Certificate.Block51Layer0_0360
import PrimeComplete.A118478Certificate.Block51Layer0_0361
import PrimeComplete.A118478Certificate.Block51Layer0_0362
import PrimeComplete.A118478Certificate.Block51Layer0_0363
import PrimeComplete.A118478Certificate.Block51Layer0_0364
import PrimeComplete.A118478Certificate.Block51Layer0_0365
import PrimeComplete.A118478Certificate.Block51Layer0_0366
import PrimeComplete.A118478Certificate.Block51Layer0_0367

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0045 : IndexChecks block51Primes (2^183) block51Pre block51Post 5760 5888 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5760 (5760+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0360
  · exact block51_layer0_0361
  · exact block51_layer0_0362
  · exact block51_layer0_0363
  · exact block51_layer0_0364
  · exact block51_layer0_0365
  · exact block51_layer0_0366
  · exact block51_layer0_0367

end PrimeComplete.A118478Certificate.ThresholdTree
