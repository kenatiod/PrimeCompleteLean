import PrimeComplete.A118478Certificate.Block51Chunk2384
import PrimeComplete.A118478Certificate.Block51Chunk2385
import PrimeComplete.A118478Certificate.Block51Chunk2386
import PrimeComplete.A118478Certificate.Block51Chunk2387
import PrimeComplete.A118478Certificate.Block51Chunk2388
import PrimeComplete.A118478Certificate.Block51Chunk2389
import PrimeComplete.A118478Certificate.Block51Chunk2390
import PrimeComplete.A118478Certificate.Block51Chunk2391

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0298 : IndexChecks block51Primes (2^183) block51Pre block51Post 4768 4784 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4768 (4768+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2384
  · exact block51_chunk2385
  · exact block51_chunk2386
  · exact block51_chunk2387
  · exact block51_chunk2388
  · exact block51_chunk2389
  · exact block51_chunk2390
  · exact block51_chunk2391

end PrimeComplete.A118478Certificate.ThresholdTree
