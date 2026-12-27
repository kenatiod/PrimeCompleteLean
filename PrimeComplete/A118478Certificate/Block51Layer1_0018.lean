import PrimeComplete.A118478Certificate.Block51Layer0_0144
import PrimeComplete.A118478Certificate.Block51Layer0_0145
import PrimeComplete.A118478Certificate.Block51Layer0_0146
import PrimeComplete.A118478Certificate.Block51Layer0_0147
import PrimeComplete.A118478Certificate.Block51Layer0_0148
import PrimeComplete.A118478Certificate.Block51Layer0_0149
import PrimeComplete.A118478Certificate.Block51Layer0_0150
import PrimeComplete.A118478Certificate.Block51Layer0_0151

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0018 : IndexChecks block51Primes (2^183) block51Pre block51Post 2304 2432 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2304 (2304+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0144
  · exact block51_layer0_0145
  · exact block51_layer0_0146
  · exact block51_layer0_0147
  · exact block51_layer0_0148
  · exact block51_layer0_0149
  · exact block51_layer0_0150
  · exact block51_layer0_0151

end PrimeComplete.A118478Certificate.ThresholdTree
