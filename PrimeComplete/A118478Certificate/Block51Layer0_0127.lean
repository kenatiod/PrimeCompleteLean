import PrimeComplete.A118478Certificate.Block51Chunk1016
import PrimeComplete.A118478Certificate.Block51Chunk1017
import PrimeComplete.A118478Certificate.Block51Chunk1018
import PrimeComplete.A118478Certificate.Block51Chunk1019
import PrimeComplete.A118478Certificate.Block51Chunk1020
import PrimeComplete.A118478Certificate.Block51Chunk1021
import PrimeComplete.A118478Certificate.Block51Chunk1022
import PrimeComplete.A118478Certificate.Block51Chunk1023

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0127 : IndexChecks block51Primes (2^183) block51Pre block51Post 2032 2048 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2032 (2032+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1016
  · exact block51_chunk1017
  · exact block51_chunk1018
  · exact block51_chunk1019
  · exact block51_chunk1020
  · exact block51_chunk1021
  · exact block51_chunk1022
  · exact block51_chunk1023

end PrimeComplete.A118478Certificate.ThresholdTree
