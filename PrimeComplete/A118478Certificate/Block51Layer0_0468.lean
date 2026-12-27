import PrimeComplete.A118478Certificate.Block51Chunk3744
import PrimeComplete.A118478Certificate.Block51Chunk3745
import PrimeComplete.A118478Certificate.Block51Chunk3746
import PrimeComplete.A118478Certificate.Block51Chunk3747
import PrimeComplete.A118478Certificate.Block51Chunk3748
import PrimeComplete.A118478Certificate.Block51Chunk3749
import PrimeComplete.A118478Certificate.Block51Chunk3750
import PrimeComplete.A118478Certificate.Block51Chunk3751

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0468 : IndexChecks block51Primes (2^183) block51Pre block51Post 7488 7504 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7488 (7488+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3744
  · exact block51_chunk3745
  · exact block51_chunk3746
  · exact block51_chunk3747
  · exact block51_chunk3748
  · exact block51_chunk3749
  · exact block51_chunk3750
  · exact block51_chunk3751

end PrimeComplete.A118478Certificate.ThresholdTree
