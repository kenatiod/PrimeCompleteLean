import PrimeComplete.A118478Certificate.Block51Chunk1808
import PrimeComplete.A118478Certificate.Block51Chunk1809
import PrimeComplete.A118478Certificate.Block51Chunk1810
import PrimeComplete.A118478Certificate.Block51Chunk1811
import PrimeComplete.A118478Certificate.Block51Chunk1812
import PrimeComplete.A118478Certificate.Block51Chunk1813
import PrimeComplete.A118478Certificate.Block51Chunk1814
import PrimeComplete.A118478Certificate.Block51Chunk1815

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0226 : IndexChecks block51Primes (2^183) block51Pre block51Post 3616 3632 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3616 (3616+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1808
  · exact block51_chunk1809
  · exact block51_chunk1810
  · exact block51_chunk1811
  · exact block51_chunk1812
  · exact block51_chunk1813
  · exact block51_chunk1814
  · exact block51_chunk1815

end PrimeComplete.A118478Certificate.ThresholdTree
