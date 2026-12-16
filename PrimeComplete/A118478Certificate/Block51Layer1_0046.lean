import PrimeComplete.A118478Certificate.Block51Layer0_0368
import PrimeComplete.A118478Certificate.Block51Layer0_0369
import PrimeComplete.A118478Certificate.Block51Layer0_0370
import PrimeComplete.A118478Certificate.Block51Layer0_0371
import PrimeComplete.A118478Certificate.Block51Layer0_0372
import PrimeComplete.A118478Certificate.Block51Layer0_0373
import PrimeComplete.A118478Certificate.Block51Layer0_0374
import PrimeComplete.A118478Certificate.Block51Layer0_0375

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0046 : IndexChecks block51Primes (2^183) block51Pre block51Post 5888 6016 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5888 (5888+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0368
  · exact block51_layer0_0369
  · exact block51_layer0_0370
  · exact block51_layer0_0371
  · exact block51_layer0_0372
  · exact block51_layer0_0373
  · exact block51_layer0_0374
  · exact block51_layer0_0375

end PrimeComplete.A118478Certificate.ThresholdTree
