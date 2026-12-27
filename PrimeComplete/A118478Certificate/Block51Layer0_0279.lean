import PrimeComplete.A118478Certificate.Block51Chunk2232
import PrimeComplete.A118478Certificate.Block51Chunk2233
import PrimeComplete.A118478Certificate.Block51Chunk2234
import PrimeComplete.A118478Certificate.Block51Chunk2235
import PrimeComplete.A118478Certificate.Block51Chunk2236
import PrimeComplete.A118478Certificate.Block51Chunk2237
import PrimeComplete.A118478Certificate.Block51Chunk2238
import PrimeComplete.A118478Certificate.Block51Chunk2239

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0279 : IndexChecks block51Primes (2^183) block51Pre block51Post 4464 4480 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4464 (4464+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2232
  · exact block51_chunk2233
  · exact block51_chunk2234
  · exact block51_chunk2235
  · exact block51_chunk2236
  · exact block51_chunk2237
  · exact block51_chunk2238
  · exact block51_chunk2239

end PrimeComplete.A118478Certificate.ThresholdTree
