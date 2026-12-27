import PrimeComplete.A118478Certificate.Block51Chunk0016
import PrimeComplete.A118478Certificate.Block51Chunk0017
import PrimeComplete.A118478Certificate.Block51Chunk0018
import PrimeComplete.A118478Certificate.Block51Chunk0019
import PrimeComplete.A118478Certificate.Block51Chunk0020
import PrimeComplete.A118478Certificate.Block51Chunk0021
import PrimeComplete.A118478Certificate.Block51Chunk0022
import PrimeComplete.A118478Certificate.Block51Chunk0023

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0002 : IndexChecks block51Primes (2^183) block51Pre block51Post 32 48 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 32 (32+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0016
  · exact block51_chunk0017
  · exact block51_chunk0018
  · exact block51_chunk0019
  · exact block51_chunk0020
  · exact block51_chunk0021
  · exact block51_chunk0022
  · exact block51_chunk0023

end PrimeComplete.A118478Certificate.ThresholdTree
