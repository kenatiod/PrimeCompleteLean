import PrimeComplete.A118478Certificate.Block51Chunk1488
import PrimeComplete.A118478Certificate.Block51Chunk1489
import PrimeComplete.A118478Certificate.Block51Chunk1490
import PrimeComplete.A118478Certificate.Block51Chunk1491
import PrimeComplete.A118478Certificate.Block51Chunk1492
import PrimeComplete.A118478Certificate.Block51Chunk1493
import PrimeComplete.A118478Certificate.Block51Chunk1494
import PrimeComplete.A118478Certificate.Block51Chunk1495

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0186 : IndexChecks block51Primes (2^183) block51Pre block51Post 2976 2992 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2976 (2976+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1488
  · exact block51_chunk1489
  · exact block51_chunk1490
  · exact block51_chunk1491
  · exact block51_chunk1492
  · exact block51_chunk1493
  · exact block51_chunk1494
  · exact block51_chunk1495

end PrimeComplete.A118478Certificate.ThresholdTree
