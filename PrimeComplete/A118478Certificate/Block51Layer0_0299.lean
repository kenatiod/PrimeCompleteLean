import PrimeComplete.A118478Certificate.Block51Chunk2392
import PrimeComplete.A118478Certificate.Block51Chunk2393
import PrimeComplete.A118478Certificate.Block51Chunk2394
import PrimeComplete.A118478Certificate.Block51Chunk2395
import PrimeComplete.A118478Certificate.Block51Chunk2396
import PrimeComplete.A118478Certificate.Block51Chunk2397
import PrimeComplete.A118478Certificate.Block51Chunk2398
import PrimeComplete.A118478Certificate.Block51Chunk2399

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0299 : IndexChecks block51Primes (2^183) block51Pre block51Post 4784 4800 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4784 (4784+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2392
  · exact block51_chunk2393
  · exact block51_chunk2394
  · exact block51_chunk2395
  · exact block51_chunk2396
  · exact block51_chunk2397
  · exact block51_chunk2398
  · exact block51_chunk2399

end PrimeComplete.A118478Certificate.ThresholdTree
