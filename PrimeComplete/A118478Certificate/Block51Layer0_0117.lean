import PrimeComplete.A118478Certificate.Block51Chunk0936
import PrimeComplete.A118478Certificate.Block51Chunk0937
import PrimeComplete.A118478Certificate.Block51Chunk0938
import PrimeComplete.A118478Certificate.Block51Chunk0939
import PrimeComplete.A118478Certificate.Block51Chunk0940
import PrimeComplete.A118478Certificate.Block51Chunk0941
import PrimeComplete.A118478Certificate.Block51Chunk0942
import PrimeComplete.A118478Certificate.Block51Chunk0943

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0117 : IndexChecks block51Primes (2^183) block51Pre block51Post 1872 1888 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1872 (1872+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0936
  · exact block51_chunk0937
  · exact block51_chunk0938
  · exact block51_chunk0939
  · exact block51_chunk0940
  · exact block51_chunk0941
  · exact block51_chunk0942
  · exact block51_chunk0943

end PrimeComplete.A118478Certificate.ThresholdTree
