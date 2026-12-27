import PrimeComplete.A118478Certificate.Block51Layer0_0232
import PrimeComplete.A118478Certificate.Block51Layer0_0233
import PrimeComplete.A118478Certificate.Block51Layer0_0234
import PrimeComplete.A118478Certificate.Block51Layer0_0235
import PrimeComplete.A118478Certificate.Block51Layer0_0236
import PrimeComplete.A118478Certificate.Block51Layer0_0237
import PrimeComplete.A118478Certificate.Block51Layer0_0238
import PrimeComplete.A118478Certificate.Block51Layer0_0239

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0029 : IndexChecks block51Primes (2^183) block51Pre block51Post 3712 3840 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3712 (3712+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0232
  · exact block51_layer0_0233
  · exact block51_layer0_0234
  · exact block51_layer0_0235
  · exact block51_layer0_0236
  · exact block51_layer0_0237
  · exact block51_layer0_0238
  · exact block51_layer0_0239

end PrimeComplete.A118478Certificate.ThresholdTree
