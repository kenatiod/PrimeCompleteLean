import PrimeComplete.A118478Certificate.Block51Chunk0008
import PrimeComplete.A118478Certificate.Block51Chunk0009
import PrimeComplete.A118478Certificate.Block51Chunk0010
import PrimeComplete.A118478Certificate.Block51Chunk0011
import PrimeComplete.A118478Certificate.Block51Chunk0012
import PrimeComplete.A118478Certificate.Block51Chunk0013
import PrimeComplete.A118478Certificate.Block51Chunk0014
import PrimeComplete.A118478Certificate.Block51Chunk0015

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0001 : IndexChecks block51Primes (2^183) block51Pre block51Post 16 32 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 16 (16+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0008
  · exact block51_chunk0009
  · exact block51_chunk0010
  · exact block51_chunk0011
  · exact block51_chunk0012
  · exact block51_chunk0013
  · exact block51_chunk0014
  · exact block51_chunk0015

end PrimeComplete.A118478Certificate.ThresholdTree
