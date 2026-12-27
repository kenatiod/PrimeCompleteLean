import PrimeComplete.A118478Certificate.Block51Layer0_0176
import PrimeComplete.A118478Certificate.Block51Layer0_0177
import PrimeComplete.A118478Certificate.Block51Layer0_0178
import PrimeComplete.A118478Certificate.Block51Layer0_0179
import PrimeComplete.A118478Certificate.Block51Layer0_0180
import PrimeComplete.A118478Certificate.Block51Layer0_0181
import PrimeComplete.A118478Certificate.Block51Layer0_0182
import PrimeComplete.A118478Certificate.Block51Layer0_0183

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0022 : IndexChecks block51Primes (2^183) block51Pre block51Post 2816 2944 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2816 (2816+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0176
  · exact block51_layer0_0177
  · exact block51_layer0_0178
  · exact block51_layer0_0179
  · exact block51_layer0_0180
  · exact block51_layer0_0181
  · exact block51_layer0_0182
  · exact block51_layer0_0183

end PrimeComplete.A118478Certificate.ThresholdTree
