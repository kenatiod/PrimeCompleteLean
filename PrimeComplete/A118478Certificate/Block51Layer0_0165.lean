import PrimeComplete.A118478Certificate.Block51Chunk1320
import PrimeComplete.A118478Certificate.Block51Chunk1321
import PrimeComplete.A118478Certificate.Block51Chunk1322
import PrimeComplete.A118478Certificate.Block51Chunk1323
import PrimeComplete.A118478Certificate.Block51Chunk1324
import PrimeComplete.A118478Certificate.Block51Chunk1325
import PrimeComplete.A118478Certificate.Block51Chunk1326
import PrimeComplete.A118478Certificate.Block51Chunk1327

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0165 : IndexChecks block51Primes (2^183) block51Pre block51Post 2640 2656 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2640 (2640+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1320
  · exact block51_chunk1321
  · exact block51_chunk1322
  · exact block51_chunk1323
  · exact block51_chunk1324
  · exact block51_chunk1325
  · exact block51_chunk1326
  · exact block51_chunk1327

end PrimeComplete.A118478Certificate.ThresholdTree
