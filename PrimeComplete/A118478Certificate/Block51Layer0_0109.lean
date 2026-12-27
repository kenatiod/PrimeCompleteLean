import PrimeComplete.A118478Certificate.Block51Chunk0872
import PrimeComplete.A118478Certificate.Block51Chunk0873
import PrimeComplete.A118478Certificate.Block51Chunk0874
import PrimeComplete.A118478Certificate.Block51Chunk0875
import PrimeComplete.A118478Certificate.Block51Chunk0876
import PrimeComplete.A118478Certificate.Block51Chunk0877
import PrimeComplete.A118478Certificate.Block51Chunk0878
import PrimeComplete.A118478Certificate.Block51Chunk0879

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0109 : IndexChecks block51Primes (2^183) block51Pre block51Post 1744 1760 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1744 (1744+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0872
  · exact block51_chunk0873
  · exact block51_chunk0874
  · exact block51_chunk0875
  · exact block51_chunk0876
  · exact block51_chunk0877
  · exact block51_chunk0878
  · exact block51_chunk0879

end PrimeComplete.A118478Certificate.ThresholdTree
