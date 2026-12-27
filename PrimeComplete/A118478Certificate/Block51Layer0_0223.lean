import PrimeComplete.A118478Certificate.Block51Chunk1784
import PrimeComplete.A118478Certificate.Block51Chunk1785
import PrimeComplete.A118478Certificate.Block51Chunk1786
import PrimeComplete.A118478Certificate.Block51Chunk1787
import PrimeComplete.A118478Certificate.Block51Chunk1788
import PrimeComplete.A118478Certificate.Block51Chunk1789
import PrimeComplete.A118478Certificate.Block51Chunk1790
import PrimeComplete.A118478Certificate.Block51Chunk1791

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0223 : IndexChecks block51Primes (2^183) block51Pre block51Post 3568 3584 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3568 (3568+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1784
  · exact block51_chunk1785
  · exact block51_chunk1786
  · exact block51_chunk1787
  · exact block51_chunk1788
  · exact block51_chunk1789
  · exact block51_chunk1790
  · exact block51_chunk1791

end PrimeComplete.A118478Certificate.ThresholdTree
