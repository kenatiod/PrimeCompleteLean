import PrimeComplete.A118478Certificate.Block51Chunk0920
import PrimeComplete.A118478Certificate.Block51Chunk0921
import PrimeComplete.A118478Certificate.Block51Chunk0922
import PrimeComplete.A118478Certificate.Block51Chunk0923
import PrimeComplete.A118478Certificate.Block51Chunk0924
import PrimeComplete.A118478Certificate.Block51Chunk0925
import PrimeComplete.A118478Certificate.Block51Chunk0926
import PrimeComplete.A118478Certificate.Block51Chunk0927

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0115 : IndexChecks block51Primes (2^183) block51Pre block51Post 1840 1856 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1840 (1840+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0920
  · exact block51_chunk0921
  · exact block51_chunk0922
  · exact block51_chunk0923
  · exact block51_chunk0924
  · exact block51_chunk0925
  · exact block51_chunk0926
  · exact block51_chunk0927

end PrimeComplete.A118478Certificate.ThresholdTree
