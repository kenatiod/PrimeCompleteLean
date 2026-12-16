import PrimeComplete.A118478Certificate.Block51Chunk2760
import PrimeComplete.A118478Certificate.Block51Chunk2761
import PrimeComplete.A118478Certificate.Block51Chunk2762
import PrimeComplete.A118478Certificate.Block51Chunk2763
import PrimeComplete.A118478Certificate.Block51Chunk2764
import PrimeComplete.A118478Certificate.Block51Chunk2765
import PrimeComplete.A118478Certificate.Block51Chunk2766
import PrimeComplete.A118478Certificate.Block51Chunk2767

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0345 : IndexChecks block51Primes (2^183) block51Pre block51Post 5520 5536 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5520 (5520+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2760
  · exact block51_chunk2761
  · exact block51_chunk2762
  · exact block51_chunk2763
  · exact block51_chunk2764
  · exact block51_chunk2765
  · exact block51_chunk2766
  · exact block51_chunk2767

end PrimeComplete.A118478Certificate.ThresholdTree
