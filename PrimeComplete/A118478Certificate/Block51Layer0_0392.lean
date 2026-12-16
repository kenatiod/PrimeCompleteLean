import PrimeComplete.A118478Certificate.Block51Chunk3136
import PrimeComplete.A118478Certificate.Block51Chunk3137
import PrimeComplete.A118478Certificate.Block51Chunk3138
import PrimeComplete.A118478Certificate.Block51Chunk3139
import PrimeComplete.A118478Certificate.Block51Chunk3140
import PrimeComplete.A118478Certificate.Block51Chunk3141
import PrimeComplete.A118478Certificate.Block51Chunk3142
import PrimeComplete.A118478Certificate.Block51Chunk3143

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0392 : IndexChecks block51Primes (2^183) block51Pre block51Post 6272 6288 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6272 (6272+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3136
  · exact block51_chunk3137
  · exact block51_chunk3138
  · exact block51_chunk3139
  · exact block51_chunk3140
  · exact block51_chunk3141
  · exact block51_chunk3142
  · exact block51_chunk3143

end PrimeComplete.A118478Certificate.ThresholdTree
