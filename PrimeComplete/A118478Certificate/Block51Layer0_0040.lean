import PrimeComplete.A118478Certificate.Block51Chunk0320
import PrimeComplete.A118478Certificate.Block51Chunk0321
import PrimeComplete.A118478Certificate.Block51Chunk0322
import PrimeComplete.A118478Certificate.Block51Chunk0323
import PrimeComplete.A118478Certificate.Block51Chunk0324
import PrimeComplete.A118478Certificate.Block51Chunk0325
import PrimeComplete.A118478Certificate.Block51Chunk0326
import PrimeComplete.A118478Certificate.Block51Chunk0327

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0040 : IndexChecks block51Primes (2^183) block51Pre block51Post 640 656 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 640 (640+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0320
  · exact block51_chunk0321
  · exact block51_chunk0322
  · exact block51_chunk0323
  · exact block51_chunk0324
  · exact block51_chunk0325
  · exact block51_chunk0326
  · exact block51_chunk0327

end PrimeComplete.A118478Certificate.ThresholdTree
