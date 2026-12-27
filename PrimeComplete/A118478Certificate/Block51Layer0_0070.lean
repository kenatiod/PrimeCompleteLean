import PrimeComplete.A118478Certificate.Block51Chunk0560
import PrimeComplete.A118478Certificate.Block51Chunk0561
import PrimeComplete.A118478Certificate.Block51Chunk0562
import PrimeComplete.A118478Certificate.Block51Chunk0563
import PrimeComplete.A118478Certificate.Block51Chunk0564
import PrimeComplete.A118478Certificate.Block51Chunk0565
import PrimeComplete.A118478Certificate.Block51Chunk0566
import PrimeComplete.A118478Certificate.Block51Chunk0567

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0070 : IndexChecks block51Primes (2^183) block51Pre block51Post 1120 1136 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1120 (1120+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0560
  · exact block51_chunk0561
  · exact block51_chunk0562
  · exact block51_chunk0563
  · exact block51_chunk0564
  · exact block51_chunk0565
  · exact block51_chunk0566
  · exact block51_chunk0567

end PrimeComplete.A118478Certificate.ThresholdTree
