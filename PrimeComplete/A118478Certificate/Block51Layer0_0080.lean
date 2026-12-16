import PrimeComplete.A118478Certificate.Block51Chunk0640
import PrimeComplete.A118478Certificate.Block51Chunk0641
import PrimeComplete.A118478Certificate.Block51Chunk0642
import PrimeComplete.A118478Certificate.Block51Chunk0643
import PrimeComplete.A118478Certificate.Block51Chunk0644
import PrimeComplete.A118478Certificate.Block51Chunk0645
import PrimeComplete.A118478Certificate.Block51Chunk0646
import PrimeComplete.A118478Certificate.Block51Chunk0647

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0080 : IndexChecks block51Primes (2^183) block51Pre block51Post 1280 1296 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1280 (1280+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0640
  · exact block51_chunk0641
  · exact block51_chunk0642
  · exact block51_chunk0643
  · exact block51_chunk0644
  · exact block51_chunk0645
  · exact block51_chunk0646
  · exact block51_chunk0647

end PrimeComplete.A118478Certificate.ThresholdTree
