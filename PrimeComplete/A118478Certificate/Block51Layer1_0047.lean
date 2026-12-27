import PrimeComplete.A118478Certificate.Block51Layer0_0376
import PrimeComplete.A118478Certificate.Block51Layer0_0377
import PrimeComplete.A118478Certificate.Block51Layer0_0378
import PrimeComplete.A118478Certificate.Block51Layer0_0379
import PrimeComplete.A118478Certificate.Block51Layer0_0380
import PrimeComplete.A118478Certificate.Block51Layer0_0381
import PrimeComplete.A118478Certificate.Block51Layer0_0382
import PrimeComplete.A118478Certificate.Block51Layer0_0383

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer1_0047 : IndexChecks block51Primes (2^183) block51Pre block51Post 6016 6144 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6016 (6016+8*16)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer0_0376
  · exact block51_layer0_0377
  · exact block51_layer0_0378
  · exact block51_layer0_0379
  · exact block51_layer0_0380
  · exact block51_layer0_0381
  · exact block51_layer0_0382
  · exact block51_layer0_0383

end PrimeComplete.A118478Certificate.ThresholdTree
