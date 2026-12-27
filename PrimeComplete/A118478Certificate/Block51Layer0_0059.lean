import PrimeComplete.A118478Certificate.Block51Chunk0472
import PrimeComplete.A118478Certificate.Block51Chunk0473
import PrimeComplete.A118478Certificate.Block51Chunk0474
import PrimeComplete.A118478Certificate.Block51Chunk0475
import PrimeComplete.A118478Certificate.Block51Chunk0476
import PrimeComplete.A118478Certificate.Block51Chunk0477
import PrimeComplete.A118478Certificate.Block51Chunk0478
import PrimeComplete.A118478Certificate.Block51Chunk0479

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0059 : IndexChecks block51Primes (2^183) block51Pre block51Post 944 960 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 944 (944+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0472
  · exact block51_chunk0473
  · exact block51_chunk0474
  · exact block51_chunk0475
  · exact block51_chunk0476
  · exact block51_chunk0477
  · exact block51_chunk0478
  · exact block51_chunk0479

end PrimeComplete.A118478Certificate.ThresholdTree
