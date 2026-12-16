import PrimeComplete.A118478Certificate.Block51Chunk0624
import PrimeComplete.A118478Certificate.Block51Chunk0625
import PrimeComplete.A118478Certificate.Block51Chunk0626
import PrimeComplete.A118478Certificate.Block51Chunk0627
import PrimeComplete.A118478Certificate.Block51Chunk0628
import PrimeComplete.A118478Certificate.Block51Chunk0629
import PrimeComplete.A118478Certificate.Block51Chunk0630
import PrimeComplete.A118478Certificate.Block51Chunk0631

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0078 : IndexChecks block51Primes (2^183) block51Pre block51Post 1248 1264 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1248 (1248+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0624
  · exact block51_chunk0625
  · exact block51_chunk0626
  · exact block51_chunk0627
  · exact block51_chunk0628
  · exact block51_chunk0629
  · exact block51_chunk0630
  · exact block51_chunk0631

end PrimeComplete.A118478Certificate.ThresholdTree
