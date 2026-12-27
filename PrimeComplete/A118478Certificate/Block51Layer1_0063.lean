import PrimeComplete.A118478Certificate.Block51Layer0_0504
import PrimeComplete.A118478Certificate.Block51Layer0_0505
import PrimeComplete.A118478Certificate.Block51Layer0_0506
import PrimeComplete.A118478Certificate.Block51Layer0_0507
import PrimeComplete.A118478Certificate.Block51Layer0_0508
import PrimeComplete.A118478Certificate.Block51Layer0_0509
import PrimeComplete.A118478Certificate.Block51Layer0_0510
import PrimeComplete.A118478Certificate.Block51Layer0_0511

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0063 : IndexChecks block51Primes (2^183) block51Pre block51Post 8064 8192 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 8064 (8064+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0504
  · exact block51_layer0_0505
  · exact block51_layer0_0506
  · exact block51_layer0_0507
  · exact block51_layer0_0508
  · exact block51_layer0_0509
  · exact block51_layer0_0510
  · exact block51_layer0_0511

end PrimeComplete.A118478Certificate.ThresholdTree
