import PrimeComplete.A118478Certificate.Block51Chunk1744
import PrimeComplete.A118478Certificate.Block51Chunk1745
import PrimeComplete.A118478Certificate.Block51Chunk1746
import PrimeComplete.A118478Certificate.Block51Chunk1747
import PrimeComplete.A118478Certificate.Block51Chunk1748
import PrimeComplete.A118478Certificate.Block51Chunk1749
import PrimeComplete.A118478Certificate.Block51Chunk1750
import PrimeComplete.A118478Certificate.Block51Chunk1751

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0218 : IndexChecks block51Primes (2^183) block51Pre block51Post 3488 3504 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3488 (3488+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1744
  · exact block51_chunk1745
  · exact block51_chunk1746
  · exact block51_chunk1747
  · exact block51_chunk1748
  · exact block51_chunk1749
  · exact block51_chunk1750
  · exact block51_chunk1751

end PrimeComplete.A118478Certificate.ThresholdTree
