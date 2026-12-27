import PrimeComplete.A118478Certificate.Block51Chunk2424
import PrimeComplete.A118478Certificate.Block51Chunk2425
import PrimeComplete.A118478Certificate.Block51Chunk2426
import PrimeComplete.A118478Certificate.Block51Chunk2427
import PrimeComplete.A118478Certificate.Block51Chunk2428
import PrimeComplete.A118478Certificate.Block51Chunk2429
import PrimeComplete.A118478Certificate.Block51Chunk2430
import PrimeComplete.A118478Certificate.Block51Chunk2431

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0303 : IndexChecks block51Primes (2^183) block51Pre block51Post 4848 4864 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4848 (4848+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2424
  · exact block51_chunk2425
  · exact block51_chunk2426
  · exact block51_chunk2427
  · exact block51_chunk2428
  · exact block51_chunk2429
  · exact block51_chunk2430
  · exact block51_chunk2431

end PrimeComplete.A118478Certificate.ThresholdTree
