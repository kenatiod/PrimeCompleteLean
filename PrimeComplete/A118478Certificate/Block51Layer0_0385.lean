import PrimeComplete.A118478Certificate.Block51Chunk3080
import PrimeComplete.A118478Certificate.Block51Chunk3081
import PrimeComplete.A118478Certificate.Block51Chunk3082
import PrimeComplete.A118478Certificate.Block51Chunk3083
import PrimeComplete.A118478Certificate.Block51Chunk3084
import PrimeComplete.A118478Certificate.Block51Chunk3085
import PrimeComplete.A118478Certificate.Block51Chunk3086
import PrimeComplete.A118478Certificate.Block51Chunk3087

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0385 : IndexChecks block51Primes (2^183) block51Pre block51Post 6160 6176 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6160 (6160+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3080
  · exact block51_chunk3081
  · exact block51_chunk3082
  · exact block51_chunk3083
  · exact block51_chunk3084
  · exact block51_chunk3085
  · exact block51_chunk3086
  · exact block51_chunk3087

end PrimeComplete.A118478Certificate.ThresholdTree
