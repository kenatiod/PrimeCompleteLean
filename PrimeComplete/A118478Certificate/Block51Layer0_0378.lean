import PrimeComplete.A118478Certificate.Block51Chunk3024
import PrimeComplete.A118478Certificate.Block51Chunk3025
import PrimeComplete.A118478Certificate.Block51Chunk3026
import PrimeComplete.A118478Certificate.Block51Chunk3027
import PrimeComplete.A118478Certificate.Block51Chunk3028
import PrimeComplete.A118478Certificate.Block51Chunk3029
import PrimeComplete.A118478Certificate.Block51Chunk3030
import PrimeComplete.A118478Certificate.Block51Chunk3031

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0378 : IndexChecks block51Primes (2^183) block51Pre block51Post 6048 6064 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6048 (6048+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3024
  · exact block51_chunk3025
  · exact block51_chunk3026
  · exact block51_chunk3027
  · exact block51_chunk3028
  · exact block51_chunk3029
  · exact block51_chunk3030
  · exact block51_chunk3031

end PrimeComplete.A118478Certificate.ThresholdTree
