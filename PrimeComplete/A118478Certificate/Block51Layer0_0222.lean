import PrimeComplete.A118478Certificate.Block51Chunk1776
import PrimeComplete.A118478Certificate.Block51Chunk1777
import PrimeComplete.A118478Certificate.Block51Chunk1778
import PrimeComplete.A118478Certificate.Block51Chunk1779
import PrimeComplete.A118478Certificate.Block51Chunk1780
import PrimeComplete.A118478Certificate.Block51Chunk1781
import PrimeComplete.A118478Certificate.Block51Chunk1782
import PrimeComplete.A118478Certificate.Block51Chunk1783

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0222 : IndexChecks block51Primes (2^183) block51Pre block51Post 3552 3568 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3552 (3552+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1776
  · exact block51_chunk1777
  · exact block51_chunk1778
  · exact block51_chunk1779
  · exact block51_chunk1780
  · exact block51_chunk1781
  · exact block51_chunk1782
  · exact block51_chunk1783

end PrimeComplete.A118478Certificate.ThresholdTree
