import PrimeComplete.A118478Certificate.Block51Chunk3112
import PrimeComplete.A118478Certificate.Block51Chunk3113
import PrimeComplete.A118478Certificate.Block51Chunk3114
import PrimeComplete.A118478Certificate.Block51Chunk3115
import PrimeComplete.A118478Certificate.Block51Chunk3116
import PrimeComplete.A118478Certificate.Block51Chunk3117
import PrimeComplete.A118478Certificate.Block51Chunk3118
import PrimeComplete.A118478Certificate.Block51Chunk3119

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0389 : IndexChecks block51Primes (2^183) block51Pre block51Post 6224 6240 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6224 (6224+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3112
  · exact block51_chunk3113
  · exact block51_chunk3114
  · exact block51_chunk3115
  · exact block51_chunk3116
  · exact block51_chunk3117
  · exact block51_chunk3118
  · exact block51_chunk3119

end PrimeComplete.A118478Certificate.ThresholdTree
