import PrimeComplete.A118478Certificate.Block51Chunk1696
import PrimeComplete.A118478Certificate.Block51Chunk1697
import PrimeComplete.A118478Certificate.Block51Chunk1698
import PrimeComplete.A118478Certificate.Block51Chunk1699
import PrimeComplete.A118478Certificate.Block51Chunk1700
import PrimeComplete.A118478Certificate.Block51Chunk1701
import PrimeComplete.A118478Certificate.Block51Chunk1702
import PrimeComplete.A118478Certificate.Block51Chunk1703

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0212 : IndexChecks block51Primes (2^183) block51Pre block51Post 3392 3408 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3392 (3392+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1696
  · exact block51_chunk1697
  · exact block51_chunk1698
  · exact block51_chunk1699
  · exact block51_chunk1700
  · exact block51_chunk1701
  · exact block51_chunk1702
  · exact block51_chunk1703

end PrimeComplete.A118478Certificate.ThresholdTree
