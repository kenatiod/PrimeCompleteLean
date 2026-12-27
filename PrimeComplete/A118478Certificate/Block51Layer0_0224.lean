import PrimeComplete.A118478Certificate.Block51Chunk1792
import PrimeComplete.A118478Certificate.Block51Chunk1793
import PrimeComplete.A118478Certificate.Block51Chunk1794
import PrimeComplete.A118478Certificate.Block51Chunk1795
import PrimeComplete.A118478Certificate.Block51Chunk1796
import PrimeComplete.A118478Certificate.Block51Chunk1797
import PrimeComplete.A118478Certificate.Block51Chunk1798
import PrimeComplete.A118478Certificate.Block51Chunk1799

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0224 : IndexChecks block51Primes (2^183) block51Pre block51Post 3584 3600 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3584 (3584+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1792
  · exact block51_chunk1793
  · exact block51_chunk1794
  · exact block51_chunk1795
  · exact block51_chunk1796
  · exact block51_chunk1797
  · exact block51_chunk1798
  · exact block51_chunk1799

end PrimeComplete.A118478Certificate.ThresholdTree
