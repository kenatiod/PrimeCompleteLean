import PrimeComplete.A118478Certificate.Block51Chunk4016
import PrimeComplete.A118478Certificate.Block51Chunk4017
import PrimeComplete.A118478Certificate.Block51Chunk4018
import PrimeComplete.A118478Certificate.Block51Chunk4019
import PrimeComplete.A118478Certificate.Block51Chunk4020
import PrimeComplete.A118478Certificate.Block51Chunk4021
import PrimeComplete.A118478Certificate.Block51Chunk4022
import PrimeComplete.A118478Certificate.Block51Chunk4023

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0502 : IndexChecks block51Primes (2^183) block51Pre block51Post 8032 8048 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 8032 (8032+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk4016
  · exact block51_chunk4017
  · exact block51_chunk4018
  · exact block51_chunk4019
  · exact block51_chunk4020
  · exact block51_chunk4021
  · exact block51_chunk4022
  · exact block51_chunk4023

end PrimeComplete.A118478Certificate.ThresholdTree
