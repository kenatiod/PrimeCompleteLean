import PrimeComplete.A118478Certificate.Block51Chunk2488
import PrimeComplete.A118478Certificate.Block51Chunk2489
import PrimeComplete.A118478Certificate.Block51Chunk2490
import PrimeComplete.A118478Certificate.Block51Chunk2491
import PrimeComplete.A118478Certificate.Block51Chunk2492
import PrimeComplete.A118478Certificate.Block51Chunk2493
import PrimeComplete.A118478Certificate.Block51Chunk2494
import PrimeComplete.A118478Certificate.Block51Chunk2495

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0311 : IndexChecks block51Primes (2^183) block51Pre block51Post 4976 4992 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4976 (4976+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2488
  · exact block51_chunk2489
  · exact block51_chunk2490
  · exact block51_chunk2491
  · exact block51_chunk2492
  · exact block51_chunk2493
  · exact block51_chunk2494
  · exact block51_chunk2495

end PrimeComplete.A118478Certificate.ThresholdTree
