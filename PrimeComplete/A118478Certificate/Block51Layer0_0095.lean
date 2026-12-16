import PrimeComplete.A118478Certificate.Block51Chunk0760
import PrimeComplete.A118478Certificate.Block51Chunk0761
import PrimeComplete.A118478Certificate.Block51Chunk0762
import PrimeComplete.A118478Certificate.Block51Chunk0763
import PrimeComplete.A118478Certificate.Block51Chunk0764
import PrimeComplete.A118478Certificate.Block51Chunk0765
import PrimeComplete.A118478Certificate.Block51Chunk0766
import PrimeComplete.A118478Certificate.Block51Chunk0767

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0095 : IndexChecks block51Primes (2^183) block51Pre block51Post 1520 1536 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1520 (1520+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0760
  · exact block51_chunk0761
  · exact block51_chunk0762
  · exact block51_chunk0763
  · exact block51_chunk0764
  · exact block51_chunk0765
  · exact block51_chunk0766
  · exact block51_chunk0767

end PrimeComplete.A118478Certificate.ThresholdTree
