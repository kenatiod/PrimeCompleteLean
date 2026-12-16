import PrimeComplete.A118478Certificate.Block51Chunk3016
import PrimeComplete.A118478Certificate.Block51Chunk3017
import PrimeComplete.A118478Certificate.Block51Chunk3018
import PrimeComplete.A118478Certificate.Block51Chunk3019
import PrimeComplete.A118478Certificate.Block51Chunk3020
import PrimeComplete.A118478Certificate.Block51Chunk3021
import PrimeComplete.A118478Certificate.Block51Chunk3022
import PrimeComplete.A118478Certificate.Block51Chunk3023

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0377 : IndexChecks block51Primes (2^183) block51Pre block51Post 6032 6048 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6032 (6032+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3016
  · exact block51_chunk3017
  · exact block51_chunk3018
  · exact block51_chunk3019
  · exact block51_chunk3020
  · exact block51_chunk3021
  · exact block51_chunk3022
  · exact block51_chunk3023

end PrimeComplete.A118478Certificate.ThresholdTree
