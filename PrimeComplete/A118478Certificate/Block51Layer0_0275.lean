import PrimeComplete.A118478Certificate.Block51Chunk2200
import PrimeComplete.A118478Certificate.Block51Chunk2201
import PrimeComplete.A118478Certificate.Block51Chunk2202
import PrimeComplete.A118478Certificate.Block51Chunk2203
import PrimeComplete.A118478Certificate.Block51Chunk2204
import PrimeComplete.A118478Certificate.Block51Chunk2205
import PrimeComplete.A118478Certificate.Block51Chunk2206
import PrimeComplete.A118478Certificate.Block51Chunk2207

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0275 : IndexChecks block51Primes (2^183) block51Pre block51Post 4400 4416 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4400 (4400+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2200
  · exact block51_chunk2201
  · exact block51_chunk2202
  · exact block51_chunk2203
  · exact block51_chunk2204
  · exact block51_chunk2205
  · exact block51_chunk2206
  · exact block51_chunk2207

end PrimeComplete.A118478Certificate.ThresholdTree
