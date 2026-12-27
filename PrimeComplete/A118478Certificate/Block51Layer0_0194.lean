import PrimeComplete.A118478Certificate.Block51Chunk1552
import PrimeComplete.A118478Certificate.Block51Chunk1553
import PrimeComplete.A118478Certificate.Block51Chunk1554
import PrimeComplete.A118478Certificate.Block51Chunk1555
import PrimeComplete.A118478Certificate.Block51Chunk1556
import PrimeComplete.A118478Certificate.Block51Chunk1557
import PrimeComplete.A118478Certificate.Block51Chunk1558
import PrimeComplete.A118478Certificate.Block51Chunk1559

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0194 : IndexChecks block51Primes (2^183) block51Pre block51Post 3104 3120 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3104 (3104+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1552
  · exact block51_chunk1553
  · exact block51_chunk1554
  · exact block51_chunk1555
  · exact block51_chunk1556
  · exact block51_chunk1557
  · exact block51_chunk1558
  · exact block51_chunk1559

end PrimeComplete.A118478Certificate.ThresholdTree
