import PrimeComplete.A118478Certificate.Block51Chunk1536
import PrimeComplete.A118478Certificate.Block51Chunk1537
import PrimeComplete.A118478Certificate.Block51Chunk1538
import PrimeComplete.A118478Certificate.Block51Chunk1539
import PrimeComplete.A118478Certificate.Block51Chunk1540
import PrimeComplete.A118478Certificate.Block51Chunk1541
import PrimeComplete.A118478Certificate.Block51Chunk1542
import PrimeComplete.A118478Certificate.Block51Chunk1543

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0192 : IndexChecks block51Primes (2^183) block51Pre block51Post 3072 3088 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3072 (3072+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1536
  · exact block51_chunk1537
  · exact block51_chunk1538
  · exact block51_chunk1539
  · exact block51_chunk1540
  · exact block51_chunk1541
  · exact block51_chunk1542
  · exact block51_chunk1543

end PrimeComplete.A118478Certificate.ThresholdTree
