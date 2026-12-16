import PrimeComplete.A118478Certificate.Block51Chunk1376
import PrimeComplete.A118478Certificate.Block51Chunk1377
import PrimeComplete.A118478Certificate.Block51Chunk1378
import PrimeComplete.A118478Certificate.Block51Chunk1379
import PrimeComplete.A118478Certificate.Block51Chunk1380
import PrimeComplete.A118478Certificate.Block51Chunk1381
import PrimeComplete.A118478Certificate.Block51Chunk1382
import PrimeComplete.A118478Certificate.Block51Chunk1383

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0172 : IndexChecks block51Primes (2^183) block51Pre block51Post 2752 2768 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2752 (2752+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1376
  · exact block51_chunk1377
  · exact block51_chunk1378
  · exact block51_chunk1379
  · exact block51_chunk1380
  · exact block51_chunk1381
  · exact block51_chunk1382
  · exact block51_chunk1383

end PrimeComplete.A118478Certificate.ThresholdTree
