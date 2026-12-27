import PrimeComplete.A118478Certificate.Block51Chunk0832
import PrimeComplete.A118478Certificate.Block51Chunk0833
import PrimeComplete.A118478Certificate.Block51Chunk0834
import PrimeComplete.A118478Certificate.Block51Chunk0835
import PrimeComplete.A118478Certificate.Block51Chunk0836
import PrimeComplete.A118478Certificate.Block51Chunk0837
import PrimeComplete.A118478Certificate.Block51Chunk0838
import PrimeComplete.A118478Certificate.Block51Chunk0839

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0104 : IndexChecks block51Primes (2^183) block51Pre block51Post 1664 1680 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1664 (1664+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0832
  · exact block51_chunk0833
  · exact block51_chunk0834
  · exact block51_chunk0835
  · exact block51_chunk0836
  · exact block51_chunk0837
  · exact block51_chunk0838
  · exact block51_chunk0839

end PrimeComplete.A118478Certificate.ThresholdTree
