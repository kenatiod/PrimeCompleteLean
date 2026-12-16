import PrimeComplete.A118478Certificate.Block51Chunk0744
import PrimeComplete.A118478Certificate.Block51Chunk0745
import PrimeComplete.A118478Certificate.Block51Chunk0746
import PrimeComplete.A118478Certificate.Block51Chunk0747
import PrimeComplete.A118478Certificate.Block51Chunk0748
import PrimeComplete.A118478Certificate.Block51Chunk0749
import PrimeComplete.A118478Certificate.Block51Chunk0750
import PrimeComplete.A118478Certificate.Block51Chunk0751

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0093 : IndexChecks block51Primes (2^183) block51Pre block51Post 1488 1504 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1488 (1488+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0744
  · exact block51_chunk0745
  · exact block51_chunk0746
  · exact block51_chunk0747
  · exact block51_chunk0748
  · exact block51_chunk0749
  · exact block51_chunk0750
  · exact block51_chunk0751

end PrimeComplete.A118478Certificate.ThresholdTree
