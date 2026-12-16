import PrimeComplete.A118478Certificate.Block51Chunk1720
import PrimeComplete.A118478Certificate.Block51Chunk1721
import PrimeComplete.A118478Certificate.Block51Chunk1722
import PrimeComplete.A118478Certificate.Block51Chunk1723
import PrimeComplete.A118478Certificate.Block51Chunk1724
import PrimeComplete.A118478Certificate.Block51Chunk1725
import PrimeComplete.A118478Certificate.Block51Chunk1726
import PrimeComplete.A118478Certificate.Block51Chunk1727

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0215 : IndexChecks block51Primes (2^183) block51Pre block51Post 3440 3456 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3440 (3440+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1720
  · exact block51_chunk1721
  · exact block51_chunk1722
  · exact block51_chunk1723
  · exact block51_chunk1724
  · exact block51_chunk1725
  · exact block51_chunk1726
  · exact block51_chunk1727

end PrimeComplete.A118478Certificate.ThresholdTree
