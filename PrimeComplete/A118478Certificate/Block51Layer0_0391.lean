import PrimeComplete.A118478Certificate.Block51Chunk3128
import PrimeComplete.A118478Certificate.Block51Chunk3129
import PrimeComplete.A118478Certificate.Block51Chunk3130
import PrimeComplete.A118478Certificate.Block51Chunk3131
import PrimeComplete.A118478Certificate.Block51Chunk3132
import PrimeComplete.A118478Certificate.Block51Chunk3133
import PrimeComplete.A118478Certificate.Block51Chunk3134
import PrimeComplete.A118478Certificate.Block51Chunk3135

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0391 : IndexChecks block51Primes (2^183) block51Pre block51Post 6256 6272 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6256 (6256+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3128
  · exact block51_chunk3129
  · exact block51_chunk3130
  · exact block51_chunk3131
  · exact block51_chunk3132
  · exact block51_chunk3133
  · exact block51_chunk3134
  · exact block51_chunk3135

end PrimeComplete.A118478Certificate.ThresholdTree
