import PrimeComplete.A118478Certificate.Block51Chunk3160
import PrimeComplete.A118478Certificate.Block51Chunk3161
import PrimeComplete.A118478Certificate.Block51Chunk3162
import PrimeComplete.A118478Certificate.Block51Chunk3163
import PrimeComplete.A118478Certificate.Block51Chunk3164
import PrimeComplete.A118478Certificate.Block51Chunk3165
import PrimeComplete.A118478Certificate.Block51Chunk3166
import PrimeComplete.A118478Certificate.Block51Chunk3167

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0395 : IndexChecks block51Primes (2^183) block51Pre block51Post 6320 6336 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6320 (6320+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3160
  · exact block51_chunk3161
  · exact block51_chunk3162
  · exact block51_chunk3163
  · exact block51_chunk3164
  · exact block51_chunk3165
  · exact block51_chunk3166
  · exact block51_chunk3167

end PrimeComplete.A118478Certificate.ThresholdTree
