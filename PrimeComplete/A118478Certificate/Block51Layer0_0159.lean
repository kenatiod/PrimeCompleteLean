import PrimeComplete.A118478Certificate.Block51Chunk1272
import PrimeComplete.A118478Certificate.Block51Chunk1273
import PrimeComplete.A118478Certificate.Block51Chunk1274
import PrimeComplete.A118478Certificate.Block51Chunk1275
import PrimeComplete.A118478Certificate.Block51Chunk1276
import PrimeComplete.A118478Certificate.Block51Chunk1277
import PrimeComplete.A118478Certificate.Block51Chunk1278
import PrimeComplete.A118478Certificate.Block51Chunk1279

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0159 : IndexChecks block51Primes (2^183) block51Pre block51Post 2544 2560 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2544 (2544+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1272
  · exact block51_chunk1273
  · exact block51_chunk1274
  · exact block51_chunk1275
  · exact block51_chunk1276
  · exact block51_chunk1277
  · exact block51_chunk1278
  · exact block51_chunk1279

end PrimeComplete.A118478Certificate.ThresholdTree
