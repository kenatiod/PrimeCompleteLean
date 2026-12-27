import PrimeComplete.A118478Certificate.Block51Chunk1312
import PrimeComplete.A118478Certificate.Block51Chunk1313
import PrimeComplete.A118478Certificate.Block51Chunk1314
import PrimeComplete.A118478Certificate.Block51Chunk1315
import PrimeComplete.A118478Certificate.Block51Chunk1316
import PrimeComplete.A118478Certificate.Block51Chunk1317
import PrimeComplete.A118478Certificate.Block51Chunk1318
import PrimeComplete.A118478Certificate.Block51Chunk1319

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0164 : IndexChecks block51Primes (2^183) block51Pre block51Post 2624 2640 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2624 (2624+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1312
  · exact block51_chunk1313
  · exact block51_chunk1314
  · exact block51_chunk1315
  · exact block51_chunk1316
  · exact block51_chunk1317
  · exact block51_chunk1318
  · exact block51_chunk1319

end PrimeComplete.A118478Certificate.ThresholdTree
