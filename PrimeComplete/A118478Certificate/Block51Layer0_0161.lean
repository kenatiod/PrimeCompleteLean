import PrimeComplete.A118478Certificate.Block51Chunk1288
import PrimeComplete.A118478Certificate.Block51Chunk1289
import PrimeComplete.A118478Certificate.Block51Chunk1290
import PrimeComplete.A118478Certificate.Block51Chunk1291
import PrimeComplete.A118478Certificate.Block51Chunk1292
import PrimeComplete.A118478Certificate.Block51Chunk1293
import PrimeComplete.A118478Certificate.Block51Chunk1294
import PrimeComplete.A118478Certificate.Block51Chunk1295

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0161 : IndexChecks block51Primes (2^183) block51Pre block51Post 2576 2592 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2576 (2576+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1288
  · exact block51_chunk1289
  · exact block51_chunk1290
  · exact block51_chunk1291
  · exact block51_chunk1292
  · exact block51_chunk1293
  · exact block51_chunk1294
  · exact block51_chunk1295

end PrimeComplete.A118478Certificate.ThresholdTree
