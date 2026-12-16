import PrimeComplete.A118478Certificate.Block51Chunk3120
import PrimeComplete.A118478Certificate.Block51Chunk3121
import PrimeComplete.A118478Certificate.Block51Chunk3122
import PrimeComplete.A118478Certificate.Block51Chunk3123
import PrimeComplete.A118478Certificate.Block51Chunk3124
import PrimeComplete.A118478Certificate.Block51Chunk3125
import PrimeComplete.A118478Certificate.Block51Chunk3126
import PrimeComplete.A118478Certificate.Block51Chunk3127

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0390 : IndexChecks block51Primes (2^183) block51Pre block51Post 6240 6256 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6240 (6240+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3120
  · exact block51_chunk3121
  · exact block51_chunk3122
  · exact block51_chunk3123
  · exact block51_chunk3124
  · exact block51_chunk3125
  · exact block51_chunk3126
  · exact block51_chunk3127

end PrimeComplete.A118478Certificate.ThresholdTree
