import PrimeComplete.A118478Certificate.Block51Layer0_0168
import PrimeComplete.A118478Certificate.Block51Layer0_0169
import PrimeComplete.A118478Certificate.Block51Layer0_0170
import PrimeComplete.A118478Certificate.Block51Layer0_0171
import PrimeComplete.A118478Certificate.Block51Layer0_0172
import PrimeComplete.A118478Certificate.Block51Layer0_0173
import PrimeComplete.A118478Certificate.Block51Layer0_0174
import PrimeComplete.A118478Certificate.Block51Layer0_0175

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0021 : IndexChecks block51Primes (2^183) block51Pre block51Post 2688 2816 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2688 (2688+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0168
  · exact block51_layer0_0169
  · exact block51_layer0_0170
  · exact block51_layer0_0171
  · exact block51_layer0_0172
  · exact block51_layer0_0173
  · exact block51_layer0_0174
  · exact block51_layer0_0175

end PrimeComplete.A118478Certificate.ThresholdTree
