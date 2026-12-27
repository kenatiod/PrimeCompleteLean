import PrimeComplete.A118478Certificate.Block51Chunk0896
import PrimeComplete.A118478Certificate.Block51Chunk0897
import PrimeComplete.A118478Certificate.Block51Chunk0898
import PrimeComplete.A118478Certificate.Block51Chunk0899
import PrimeComplete.A118478Certificate.Block51Chunk0900
import PrimeComplete.A118478Certificate.Block51Chunk0901
import PrimeComplete.A118478Certificate.Block51Chunk0902
import PrimeComplete.A118478Certificate.Block51Chunk0903

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0112 : IndexChecks block51Primes (2^183) block51Pre block51Post 1792 1808 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1792 (1792+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0896
  · exact block51_chunk0897
  · exact block51_chunk0898
  · exact block51_chunk0899
  · exact block51_chunk0900
  · exact block51_chunk0901
  · exact block51_chunk0902
  · exact block51_chunk0903

end PrimeComplete.A118478Certificate.ThresholdTree
