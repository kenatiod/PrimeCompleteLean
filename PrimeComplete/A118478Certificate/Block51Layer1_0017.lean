import PrimeComplete.A118478Certificate.Block51Layer0_0136
import PrimeComplete.A118478Certificate.Block51Layer0_0137
import PrimeComplete.A118478Certificate.Block51Layer0_0138
import PrimeComplete.A118478Certificate.Block51Layer0_0139
import PrimeComplete.A118478Certificate.Block51Layer0_0140
import PrimeComplete.A118478Certificate.Block51Layer0_0141
import PrimeComplete.A118478Certificate.Block51Layer0_0142
import PrimeComplete.A118478Certificate.Block51Layer0_0143

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0017 : IndexChecks block51Primes (2^183) block51Pre block51Post 2176 2304 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2176 (2176+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0136
  · exact block51_layer0_0137
  · exact block51_layer0_0138
  · exact block51_layer0_0139
  · exact block51_layer0_0140
  · exact block51_layer0_0141
  · exact block51_layer0_0142
  · exact block51_layer0_0143

end PrimeComplete.A118478Certificate.ThresholdTree
