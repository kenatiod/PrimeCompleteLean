import PrimeComplete.A118478Certificate.Block51Chunk3200
import PrimeComplete.A118478Certificate.Block51Chunk3201
import PrimeComplete.A118478Certificate.Block51Chunk3202
import PrimeComplete.A118478Certificate.Block51Chunk3203
import PrimeComplete.A118478Certificate.Block51Chunk3204
import PrimeComplete.A118478Certificate.Block51Chunk3205
import PrimeComplete.A118478Certificate.Block51Chunk3206
import PrimeComplete.A118478Certificate.Block51Chunk3207

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0400 : IndexChecks block51Primes (2^183) block51Pre block51Post 6400 6416 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6400 (6400+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3200
  · exact block51_chunk3201
  · exact block51_chunk3202
  · exact block51_chunk3203
  · exact block51_chunk3204
  · exact block51_chunk3205
  · exact block51_chunk3206
  · exact block51_chunk3207

end PrimeComplete.A118478Certificate.ThresholdTree
