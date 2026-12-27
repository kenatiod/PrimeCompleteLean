import PrimeComplete.A118478Certificate.Block51Chunk2728
import PrimeComplete.A118478Certificate.Block51Chunk2729
import PrimeComplete.A118478Certificate.Block51Chunk2730
import PrimeComplete.A118478Certificate.Block51Chunk2731
import PrimeComplete.A118478Certificate.Block51Chunk2732
import PrimeComplete.A118478Certificate.Block51Chunk2733
import PrimeComplete.A118478Certificate.Block51Chunk2734
import PrimeComplete.A118478Certificate.Block51Chunk2735

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0341 : IndexChecks block51Primes (2^183) block51Pre block51Post 5456 5472 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5456 (5456+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2728
  · exact block51_chunk2729
  · exact block51_chunk2730
  · exact block51_chunk2731
  · exact block51_chunk2732
  · exact block51_chunk2733
  · exact block51_chunk2734
  · exact block51_chunk2735

end PrimeComplete.A118478Certificate.ThresholdTree
