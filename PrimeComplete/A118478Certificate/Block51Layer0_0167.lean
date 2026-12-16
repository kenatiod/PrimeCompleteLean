import PrimeComplete.A118478Certificate.Block51Chunk1336
import PrimeComplete.A118478Certificate.Block51Chunk1337
import PrimeComplete.A118478Certificate.Block51Chunk1338
import PrimeComplete.A118478Certificate.Block51Chunk1339
import PrimeComplete.A118478Certificate.Block51Chunk1340
import PrimeComplete.A118478Certificate.Block51Chunk1341
import PrimeComplete.A118478Certificate.Block51Chunk1342
import PrimeComplete.A118478Certificate.Block51Chunk1343

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0167 : IndexChecks block51Primes (2^183) block51Pre block51Post 2672 2688 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2672 (2672+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1336
  · exact block51_chunk1337
  · exact block51_chunk1338
  · exact block51_chunk1339
  · exact block51_chunk1340
  · exact block51_chunk1341
  · exact block51_chunk1342
  · exact block51_chunk1343

end PrimeComplete.A118478Certificate.ThresholdTree
