import PrimeComplete.A118478Certificate.Block51Chunk2752
import PrimeComplete.A118478Certificate.Block51Chunk2753
import PrimeComplete.A118478Certificate.Block51Chunk2754
import PrimeComplete.A118478Certificate.Block51Chunk2755
import PrimeComplete.A118478Certificate.Block51Chunk2756
import PrimeComplete.A118478Certificate.Block51Chunk2757
import PrimeComplete.A118478Certificate.Block51Chunk2758
import PrimeComplete.A118478Certificate.Block51Chunk2759

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0344 : IndexChecks block51Primes (2^183) block51Pre block51Post 5504 5520 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5504 (5504+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2752
  · exact block51_chunk2753
  · exact block51_chunk2754
  · exact block51_chunk2755
  · exact block51_chunk2756
  · exact block51_chunk2757
  · exact block51_chunk2758
  · exact block51_chunk2759

end PrimeComplete.A118478Certificate.ThresholdTree
