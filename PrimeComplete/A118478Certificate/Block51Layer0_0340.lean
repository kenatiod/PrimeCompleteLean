import PrimeComplete.A118478Certificate.Block51Chunk2720
import PrimeComplete.A118478Certificate.Block51Chunk2721
import PrimeComplete.A118478Certificate.Block51Chunk2722
import PrimeComplete.A118478Certificate.Block51Chunk2723
import PrimeComplete.A118478Certificate.Block51Chunk2724
import PrimeComplete.A118478Certificate.Block51Chunk2725
import PrimeComplete.A118478Certificate.Block51Chunk2726
import PrimeComplete.A118478Certificate.Block51Chunk2727

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0340 : IndexChecks block51Primes (2^183) block51Pre block51Post 5440 5456 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5440 (5440+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2720
  · exact block51_chunk2721
  · exact block51_chunk2722
  · exact block51_chunk2723
  · exact block51_chunk2724
  · exact block51_chunk2725
  · exact block51_chunk2726
  · exact block51_chunk2727

end PrimeComplete.A118478Certificate.ThresholdTree
