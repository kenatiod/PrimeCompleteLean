import PrimeComplete.A118478Certificate.Block51Chunk3144
import PrimeComplete.A118478Certificate.Block51Chunk3145
import PrimeComplete.A118478Certificate.Block51Chunk3146
import PrimeComplete.A118478Certificate.Block51Chunk3147
import PrimeComplete.A118478Certificate.Block51Chunk3148
import PrimeComplete.A118478Certificate.Block51Chunk3149
import PrimeComplete.A118478Certificate.Block51Chunk3150
import PrimeComplete.A118478Certificate.Block51Chunk3151

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0393 : IndexChecks block51Primes (2^183) block51Pre block51Post 6288 6304 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6288 (6288+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3144
  · exact block51_chunk3145
  · exact block51_chunk3146
  · exact block51_chunk3147
  · exact block51_chunk3148
  · exact block51_chunk3149
  · exact block51_chunk3150
  · exact block51_chunk3151

end PrimeComplete.A118478Certificate.ThresholdTree
