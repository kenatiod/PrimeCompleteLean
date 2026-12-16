import PrimeComplete.A118478Certificate.Block51Layer0_0040
import PrimeComplete.A118478Certificate.Block51Layer0_0041
import PrimeComplete.A118478Certificate.Block51Layer0_0042
import PrimeComplete.A118478Certificate.Block51Layer0_0043
import PrimeComplete.A118478Certificate.Block51Layer0_0044
import PrimeComplete.A118478Certificate.Block51Layer0_0045
import PrimeComplete.A118478Certificate.Block51Layer0_0046
import PrimeComplete.A118478Certificate.Block51Layer0_0047

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0005 : IndexChecks block51Primes (2^183) block51Pre block51Post 640 768 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 640 (640+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0040
  · exact block51_layer0_0041
  · exact block51_layer0_0042
  · exact block51_layer0_0043
  · exact block51_layer0_0044
  · exact block51_layer0_0045
  · exact block51_layer0_0046
  · exact block51_layer0_0047

end PrimeComplete.A118478Certificate.ThresholdTree
