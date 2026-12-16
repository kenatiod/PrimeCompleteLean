import PrimeComplete.A118478Certificate.Block51Chunk2544
import PrimeComplete.A118478Certificate.Block51Chunk2545
import PrimeComplete.A118478Certificate.Block51Chunk2546
import PrimeComplete.A118478Certificate.Block51Chunk2547
import PrimeComplete.A118478Certificate.Block51Chunk2548
import PrimeComplete.A118478Certificate.Block51Chunk2549
import PrimeComplete.A118478Certificate.Block51Chunk2550
import PrimeComplete.A118478Certificate.Block51Chunk2551

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0318 : IndexChecks block51Primes (2^183) block51Pre block51Post 5088 5104 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5088 (5088+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2544
  · exact block51_chunk2545
  · exact block51_chunk2546
  · exact block51_chunk2547
  · exact block51_chunk2548
  · exact block51_chunk2549
  · exact block51_chunk2550
  · exact block51_chunk2551

end PrimeComplete.A118478Certificate.ThresholdTree
