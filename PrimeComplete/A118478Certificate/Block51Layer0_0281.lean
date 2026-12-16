import PrimeComplete.A118478Certificate.Block51Chunk2248
import PrimeComplete.A118478Certificate.Block51Chunk2249
import PrimeComplete.A118478Certificate.Block51Chunk2250
import PrimeComplete.A118478Certificate.Block51Chunk2251
import PrimeComplete.A118478Certificate.Block51Chunk2252
import PrimeComplete.A118478Certificate.Block51Chunk2253
import PrimeComplete.A118478Certificate.Block51Chunk2254
import PrimeComplete.A118478Certificate.Block51Chunk2255

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0281 : IndexChecks block51Primes (2^183) block51Pre block51Post 4496 4512 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4496 (4496+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2248
  · exact block51_chunk2249
  · exact block51_chunk2250
  · exact block51_chunk2251
  · exact block51_chunk2252
  · exact block51_chunk2253
  · exact block51_chunk2254
  · exact block51_chunk2255

end PrimeComplete.A118478Certificate.ThresholdTree
