import PrimeComplete.A118478Certificate.Block51Chunk2216
import PrimeComplete.A118478Certificate.Block51Chunk2217
import PrimeComplete.A118478Certificate.Block51Chunk2218
import PrimeComplete.A118478Certificate.Block51Chunk2219
import PrimeComplete.A118478Certificate.Block51Chunk2220
import PrimeComplete.A118478Certificate.Block51Chunk2221
import PrimeComplete.A118478Certificate.Block51Chunk2222
import PrimeComplete.A118478Certificate.Block51Chunk2223

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0277 : IndexChecks block51Primes (2^183) block51Pre block51Post 4432 4448 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4432 (4432+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2216
  · exact block51_chunk2217
  · exact block51_chunk2218
  · exact block51_chunk2219
  · exact block51_chunk2220
  · exact block51_chunk2221
  · exact block51_chunk2222
  · exact block51_chunk2223

end PrimeComplete.A118478Certificate.ThresholdTree
