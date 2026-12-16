import PrimeComplete.A118478Certificate.Block51Chunk0848
import PrimeComplete.A118478Certificate.Block51Chunk0849
import PrimeComplete.A118478Certificate.Block51Chunk0850
import PrimeComplete.A118478Certificate.Block51Chunk0851
import PrimeComplete.A118478Certificate.Block51Chunk0852
import PrimeComplete.A118478Certificate.Block51Chunk0853
import PrimeComplete.A118478Certificate.Block51Chunk0854
import PrimeComplete.A118478Certificate.Block51Chunk0855

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0106 : IndexChecks block51Primes (2^183) block51Pre block51Post 1696 1712 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1696 (1696+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0848
  · exact block51_chunk0849
  · exact block51_chunk0850
  · exact block51_chunk0851
  · exact block51_chunk0852
  · exact block51_chunk0853
  · exact block51_chunk0854
  · exact block51_chunk0855

end PrimeComplete.A118478Certificate.ThresholdTree
