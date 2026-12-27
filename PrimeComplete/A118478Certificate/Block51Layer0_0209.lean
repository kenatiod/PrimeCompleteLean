import PrimeComplete.A118478Certificate.Block51Chunk1672
import PrimeComplete.A118478Certificate.Block51Chunk1673
import PrimeComplete.A118478Certificate.Block51Chunk1674
import PrimeComplete.A118478Certificate.Block51Chunk1675
import PrimeComplete.A118478Certificate.Block51Chunk1676
import PrimeComplete.A118478Certificate.Block51Chunk1677
import PrimeComplete.A118478Certificate.Block51Chunk1678
import PrimeComplete.A118478Certificate.Block51Chunk1679

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0209 : IndexChecks block51Primes (2^183) block51Pre block51Post 3344 3360 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3344 (3344+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1672
  · exact block51_chunk1673
  · exact block51_chunk1674
  · exact block51_chunk1675
  · exact block51_chunk1676
  · exact block51_chunk1677
  · exact block51_chunk1678
  · exact block51_chunk1679

end PrimeComplete.A118478Certificate.ThresholdTree
