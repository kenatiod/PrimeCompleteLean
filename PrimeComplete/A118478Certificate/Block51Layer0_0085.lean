import PrimeComplete.A118478Certificate.Block51Chunk0680
import PrimeComplete.A118478Certificate.Block51Chunk0681
import PrimeComplete.A118478Certificate.Block51Chunk0682
import PrimeComplete.A118478Certificate.Block51Chunk0683
import PrimeComplete.A118478Certificate.Block51Chunk0684
import PrimeComplete.A118478Certificate.Block51Chunk0685
import PrimeComplete.A118478Certificate.Block51Chunk0686
import PrimeComplete.A118478Certificate.Block51Chunk0687

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0085 : IndexChecks block51Primes (2^183) block51Pre block51Post 1360 1376 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1360 (1360+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0680
  · exact block51_chunk0681
  · exact block51_chunk0682
  · exact block51_chunk0683
  · exact block51_chunk0684
  · exact block51_chunk0685
  · exact block51_chunk0686
  · exact block51_chunk0687

end PrimeComplete.A118478Certificate.ThresholdTree
