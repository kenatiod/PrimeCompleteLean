import PrimeComplete.A118478Certificate.Block51Chunk4064
import PrimeComplete.A118478Certificate.Block51Chunk4065
import PrimeComplete.A118478Certificate.Block51Chunk4066
import PrimeComplete.A118478Certificate.Block51Chunk4067
import PrimeComplete.A118478Certificate.Block51Chunk4068
import PrimeComplete.A118478Certificate.Block51Chunk4069
import PrimeComplete.A118478Certificate.Block51Chunk4070
import PrimeComplete.A118478Certificate.Block51Chunk4071

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0508 : IndexChecks block51Primes (2^183) block51Pre block51Post 8128 8144 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 8128 (8128+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk4064
  · exact block51_chunk4065
  · exact block51_chunk4066
  · exact block51_chunk4067
  · exact block51_chunk4068
  · exact block51_chunk4069
  · exact block51_chunk4070
  · exact block51_chunk4071

end PrimeComplete.A118478Certificate.ThresholdTree
