import PrimeComplete.A118478Certificate.Block51Chunk1712
import PrimeComplete.A118478Certificate.Block51Chunk1713
import PrimeComplete.A118478Certificate.Block51Chunk1714
import PrimeComplete.A118478Certificate.Block51Chunk1715
import PrimeComplete.A118478Certificate.Block51Chunk1716
import PrimeComplete.A118478Certificate.Block51Chunk1717
import PrimeComplete.A118478Certificate.Block51Chunk1718
import PrimeComplete.A118478Certificate.Block51Chunk1719

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0214 : IndexChecks block51Primes (2^183) block51Pre block51Post 3424 3440 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3424 (3424+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1712
  · exact block51_chunk1713
  · exact block51_chunk1714
  · exact block51_chunk1715
  · exact block51_chunk1716
  · exact block51_chunk1717
  · exact block51_chunk1718
  · exact block51_chunk1719

end PrimeComplete.A118478Certificate.ThresholdTree
