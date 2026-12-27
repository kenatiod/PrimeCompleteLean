import PrimeComplete.A118478Certificate.Block51Chunk0000
import PrimeComplete.A118478Certificate.Block51Chunk0001
import PrimeComplete.A118478Certificate.Block51Chunk0002
import PrimeComplete.A118478Certificate.Block51Chunk0003
import PrimeComplete.A118478Certificate.Block51Chunk0004
import PrimeComplete.A118478Certificate.Block51Chunk0005
import PrimeComplete.A118478Certificate.Block51Chunk0006
import PrimeComplete.A118478Certificate.Block51Chunk0007

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0000 : IndexChecks block51Primes (2^183) block51Pre block51Post 0 16 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 0 (0+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0000
  · exact block51_chunk0001
  · exact block51_chunk0002
  · exact block51_chunk0003
  · exact block51_chunk0004
  · exact block51_chunk0005
  · exact block51_chunk0006
  · exact block51_chunk0007

end PrimeComplete.A118478Certificate.ThresholdTree
