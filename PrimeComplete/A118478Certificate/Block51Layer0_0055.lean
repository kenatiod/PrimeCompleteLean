import PrimeComplete.A118478Certificate.Block51Chunk0440
import PrimeComplete.A118478Certificate.Block51Chunk0441
import PrimeComplete.A118478Certificate.Block51Chunk0442
import PrimeComplete.A118478Certificate.Block51Chunk0443
import PrimeComplete.A118478Certificate.Block51Chunk0444
import PrimeComplete.A118478Certificate.Block51Chunk0445
import PrimeComplete.A118478Certificate.Block51Chunk0446
import PrimeComplete.A118478Certificate.Block51Chunk0447

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0055 : IndexChecks block51Primes (2^183) block51Pre block51Post 880 896 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 880 (880+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0440
  · exact block51_chunk0441
  · exact block51_chunk0442
  · exact block51_chunk0443
  · exact block51_chunk0444
  · exact block51_chunk0445
  · exact block51_chunk0446
  · exact block51_chunk0447

end PrimeComplete.A118478Certificate.ThresholdTree
