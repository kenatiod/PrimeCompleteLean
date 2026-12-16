import PrimeComplete.A118478Certificate.Block51Chunk1472
import PrimeComplete.A118478Certificate.Block51Chunk1473
import PrimeComplete.A118478Certificate.Block51Chunk1474
import PrimeComplete.A118478Certificate.Block51Chunk1475
import PrimeComplete.A118478Certificate.Block51Chunk1476
import PrimeComplete.A118478Certificate.Block51Chunk1477
import PrimeComplete.A118478Certificate.Block51Chunk1478
import PrimeComplete.A118478Certificate.Block51Chunk1479

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0184 : IndexChecks block51Primes (2^183) block51Pre block51Post 2944 2960 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2944 (2944+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1472
  · exact block51_chunk1473
  · exact block51_chunk1474
  · exact block51_chunk1475
  · exact block51_chunk1476
  · exact block51_chunk1477
  · exact block51_chunk1478
  · exact block51_chunk1479

end PrimeComplete.A118478Certificate.ThresholdTree
