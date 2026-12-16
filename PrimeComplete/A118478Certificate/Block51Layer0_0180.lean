import PrimeComplete.A118478Certificate.Block51Chunk1440
import PrimeComplete.A118478Certificate.Block51Chunk1441
import PrimeComplete.A118478Certificate.Block51Chunk1442
import PrimeComplete.A118478Certificate.Block51Chunk1443
import PrimeComplete.A118478Certificate.Block51Chunk1444
import PrimeComplete.A118478Certificate.Block51Chunk1445
import PrimeComplete.A118478Certificate.Block51Chunk1446
import PrimeComplete.A118478Certificate.Block51Chunk1447

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0180 : IndexChecks block51Primes (2^183) block51Pre block51Post 2880 2896 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2880 (2880+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1440
  · exact block51_chunk1441
  · exact block51_chunk1442
  · exact block51_chunk1443
  · exact block51_chunk1444
  · exact block51_chunk1445
  · exact block51_chunk1446
  · exact block51_chunk1447

end PrimeComplete.A118478Certificate.ThresholdTree
