import PrimeComplete.A118478Certificate.Block51Chunk0736
import PrimeComplete.A118478Certificate.Block51Chunk0737
import PrimeComplete.A118478Certificate.Block51Chunk0738
import PrimeComplete.A118478Certificate.Block51Chunk0739
import PrimeComplete.A118478Certificate.Block51Chunk0740
import PrimeComplete.A118478Certificate.Block51Chunk0741
import PrimeComplete.A118478Certificate.Block51Chunk0742
import PrimeComplete.A118478Certificate.Block51Chunk0743

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0092 : IndexChecks block51Primes (2^183) block51Pre block51Post 1472 1488 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1472 (1472+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0736
  · exact block51_chunk0737
  · exact block51_chunk0738
  · exact block51_chunk0739
  · exact block51_chunk0740
  · exact block51_chunk0741
  · exact block51_chunk0742
  · exact block51_chunk0743

end PrimeComplete.A118478Certificate.ThresholdTree
