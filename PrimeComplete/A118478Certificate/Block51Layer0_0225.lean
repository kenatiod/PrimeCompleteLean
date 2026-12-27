import PrimeComplete.A118478Certificate.Block51Chunk1800
import PrimeComplete.A118478Certificate.Block51Chunk1801
import PrimeComplete.A118478Certificate.Block51Chunk1802
import PrimeComplete.A118478Certificate.Block51Chunk1803
import PrimeComplete.A118478Certificate.Block51Chunk1804
import PrimeComplete.A118478Certificate.Block51Chunk1805
import PrimeComplete.A118478Certificate.Block51Chunk1806
import PrimeComplete.A118478Certificate.Block51Chunk1807

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0225 : IndexChecks block51Primes (2^183) block51Pre block51Post 3600 3616 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3600 (3600+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1800
  · exact block51_chunk1801
  · exact block51_chunk1802
  · exact block51_chunk1803
  · exact block51_chunk1804
  · exact block51_chunk1805
  · exact block51_chunk1806
  · exact block51_chunk1807

end PrimeComplete.A118478Certificate.ThresholdTree
