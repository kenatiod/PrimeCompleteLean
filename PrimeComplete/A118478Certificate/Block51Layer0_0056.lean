import PrimeComplete.A118478Certificate.Block51Chunk0448
import PrimeComplete.A118478Certificate.Block51Chunk0449
import PrimeComplete.A118478Certificate.Block51Chunk0450
import PrimeComplete.A118478Certificate.Block51Chunk0451
import PrimeComplete.A118478Certificate.Block51Chunk0452
import PrimeComplete.A118478Certificate.Block51Chunk0453
import PrimeComplete.A118478Certificate.Block51Chunk0454
import PrimeComplete.A118478Certificate.Block51Chunk0455

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0056 : IndexChecks block51Primes (2^183) block51Pre block51Post 896 912 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 896 (896+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0448
  · exact block51_chunk0449
  · exact block51_chunk0450
  · exact block51_chunk0451
  · exact block51_chunk0452
  · exact block51_chunk0453
  · exact block51_chunk0454
  · exact block51_chunk0455

end PrimeComplete.A118478Certificate.ThresholdTree
