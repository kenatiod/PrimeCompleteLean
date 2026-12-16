import PrimeComplete.A118478Certificate.Block51Layer0_0160
import PrimeComplete.A118478Certificate.Block51Layer0_0161
import PrimeComplete.A118478Certificate.Block51Layer0_0162
import PrimeComplete.A118478Certificate.Block51Layer0_0163
import PrimeComplete.A118478Certificate.Block51Layer0_0164
import PrimeComplete.A118478Certificate.Block51Layer0_0165
import PrimeComplete.A118478Certificate.Block51Layer0_0166
import PrimeComplete.A118478Certificate.Block51Layer0_0167

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0020 : IndexChecks block51Primes (2^183) block51Pre block51Post 2560 2688 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2560 (2560+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0160
  · exact block51_layer0_0161
  · exact block51_layer0_0162
  · exact block51_layer0_0163
  · exact block51_layer0_0164
  · exact block51_layer0_0165
  · exact block51_layer0_0166
  · exact block51_layer0_0167

end PrimeComplete.A118478Certificate.ThresholdTree
