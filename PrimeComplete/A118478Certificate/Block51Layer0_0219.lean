import PrimeComplete.A118478Certificate.Block51Chunk1752
import PrimeComplete.A118478Certificate.Block51Chunk1753
import PrimeComplete.A118478Certificate.Block51Chunk1754
import PrimeComplete.A118478Certificate.Block51Chunk1755
import PrimeComplete.A118478Certificate.Block51Chunk1756
import PrimeComplete.A118478Certificate.Block51Chunk1757
import PrimeComplete.A118478Certificate.Block51Chunk1758
import PrimeComplete.A118478Certificate.Block51Chunk1759

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0219 : IndexChecks block51Primes (2^183) block51Pre block51Post 3504 3520 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3504 (3504+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1752
  · exact block51_chunk1753
  · exact block51_chunk1754
  · exact block51_chunk1755
  · exact block51_chunk1756
  · exact block51_chunk1757
  · exact block51_chunk1758
  · exact block51_chunk1759

end PrimeComplete.A118478Certificate.ThresholdTree
