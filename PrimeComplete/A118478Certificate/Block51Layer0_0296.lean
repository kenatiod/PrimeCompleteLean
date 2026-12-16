import PrimeComplete.A118478Certificate.Block51Chunk2368
import PrimeComplete.A118478Certificate.Block51Chunk2369
import PrimeComplete.A118478Certificate.Block51Chunk2370
import PrimeComplete.A118478Certificate.Block51Chunk2371
import PrimeComplete.A118478Certificate.Block51Chunk2372
import PrimeComplete.A118478Certificate.Block51Chunk2373
import PrimeComplete.A118478Certificate.Block51Chunk2374
import PrimeComplete.A118478Certificate.Block51Chunk2375

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0296 : IndexChecks block51Primes (2^183) block51Pre block51Post 4736 4752 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4736 (4736+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2368
  · exact block51_chunk2369
  · exact block51_chunk2370
  · exact block51_chunk2371
  · exact block51_chunk2372
  · exact block51_chunk2373
  · exact block51_chunk2374
  · exact block51_chunk2375

end PrimeComplete.A118478Certificate.ThresholdTree
