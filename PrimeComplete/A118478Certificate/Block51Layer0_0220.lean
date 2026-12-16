import PrimeComplete.A118478Certificate.Block51Chunk1760
import PrimeComplete.A118478Certificate.Block51Chunk1761
import PrimeComplete.A118478Certificate.Block51Chunk1762
import PrimeComplete.A118478Certificate.Block51Chunk1763
import PrimeComplete.A118478Certificate.Block51Chunk1764
import PrimeComplete.A118478Certificate.Block51Chunk1765
import PrimeComplete.A118478Certificate.Block51Chunk1766
import PrimeComplete.A118478Certificate.Block51Chunk1767

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0220 : IndexChecks block51Primes (2^183) block51Pre block51Post 3520 3536 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3520 (3520+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1760
  · exact block51_chunk1761
  · exact block51_chunk1762
  · exact block51_chunk1763
  · exact block51_chunk1764
  · exact block51_chunk1765
  · exact block51_chunk1766
  · exact block51_chunk1767

end PrimeComplete.A118478Certificate.ThresholdTree
