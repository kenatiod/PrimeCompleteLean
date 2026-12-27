import PrimeComplete.A118478Certificate.Block51Chunk2472
import PrimeComplete.A118478Certificate.Block51Chunk2473
import PrimeComplete.A118478Certificate.Block51Chunk2474
import PrimeComplete.A118478Certificate.Block51Chunk2475
import PrimeComplete.A118478Certificate.Block51Chunk2476
import PrimeComplete.A118478Certificate.Block51Chunk2477
import PrimeComplete.A118478Certificate.Block51Chunk2478
import PrimeComplete.A118478Certificate.Block51Chunk2479

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0309 : IndexChecks block51Primes (2^183) block51Pre block51Post 4944 4960 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4944 (4944+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2472
  · exact block51_chunk2473
  · exact block51_chunk2474
  · exact block51_chunk2475
  · exact block51_chunk2476
  · exact block51_chunk2477
  · exact block51_chunk2478
  · exact block51_chunk2479

end PrimeComplete.A118478Certificate.ThresholdTree
