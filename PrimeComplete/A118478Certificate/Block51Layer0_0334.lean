import PrimeComplete.A118478Certificate.Block51Chunk2672
import PrimeComplete.A118478Certificate.Block51Chunk2673
import PrimeComplete.A118478Certificate.Block51Chunk2674
import PrimeComplete.A118478Certificate.Block51Chunk2675
import PrimeComplete.A118478Certificate.Block51Chunk2676
import PrimeComplete.A118478Certificate.Block51Chunk2677
import PrimeComplete.A118478Certificate.Block51Chunk2678
import PrimeComplete.A118478Certificate.Block51Chunk2679

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0334 : IndexChecks block51Primes (2^183) block51Pre block51Post 5344 5360 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5344 (5344+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2672
  · exact block51_chunk2673
  · exact block51_chunk2674
  · exact block51_chunk2675
  · exact block51_chunk2676
  · exact block51_chunk2677
  · exact block51_chunk2678
  · exact block51_chunk2679

end PrimeComplete.A118478Certificate.ThresholdTree
