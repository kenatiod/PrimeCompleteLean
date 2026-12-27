import PrimeComplete.A118478Certificate.Block51Chunk0032
import PrimeComplete.A118478Certificate.Block51Chunk0033
import PrimeComplete.A118478Certificate.Block51Chunk0034
import PrimeComplete.A118478Certificate.Block51Chunk0035
import PrimeComplete.A118478Certificate.Block51Chunk0036
import PrimeComplete.A118478Certificate.Block51Chunk0037
import PrimeComplete.A118478Certificate.Block51Chunk0038
import PrimeComplete.A118478Certificate.Block51Chunk0039

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0004 : IndexChecks block51Primes (2^183) block51Pre block51Post 64 80 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 64 (64+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0032
  · exact block51_chunk0033
  · exact block51_chunk0034
  · exact block51_chunk0035
  · exact block51_chunk0036
  · exact block51_chunk0037
  · exact block51_chunk0038
  · exact block51_chunk0039

end PrimeComplete.A118478Certificate.ThresholdTree
