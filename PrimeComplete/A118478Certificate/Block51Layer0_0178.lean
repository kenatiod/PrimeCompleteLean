import PrimeComplete.A118478Certificate.Block51Chunk1424
import PrimeComplete.A118478Certificate.Block51Chunk1425
import PrimeComplete.A118478Certificate.Block51Chunk1426
import PrimeComplete.A118478Certificate.Block51Chunk1427
import PrimeComplete.A118478Certificate.Block51Chunk1428
import PrimeComplete.A118478Certificate.Block51Chunk1429
import PrimeComplete.A118478Certificate.Block51Chunk1430
import PrimeComplete.A118478Certificate.Block51Chunk1431

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0178 : IndexChecks block51Primes (2^183) block51Pre block51Post 2848 2864 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2848 (2848+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1424
  · exact block51_chunk1425
  · exact block51_chunk1426
  · exact block51_chunk1427
  · exact block51_chunk1428
  · exact block51_chunk1429
  · exact block51_chunk1430
  · exact block51_chunk1431

end PrimeComplete.A118478Certificate.ThresholdTree
