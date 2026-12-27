import PrimeComplete.A118478Certificate.Block51Chunk1328
import PrimeComplete.A118478Certificate.Block51Chunk1329
import PrimeComplete.A118478Certificate.Block51Chunk1330
import PrimeComplete.A118478Certificate.Block51Chunk1331
import PrimeComplete.A118478Certificate.Block51Chunk1332
import PrimeComplete.A118478Certificate.Block51Chunk1333
import PrimeComplete.A118478Certificate.Block51Chunk1334
import PrimeComplete.A118478Certificate.Block51Chunk1335

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0166 : IndexChecks block51Primes (2^183) block51Pre block51Post 2656 2672 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2656 (2656+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1328
  · exact block51_chunk1329
  · exact block51_chunk1330
  · exact block51_chunk1331
  · exact block51_chunk1332
  · exact block51_chunk1333
  · exact block51_chunk1334
  · exact block51_chunk1335

end PrimeComplete.A118478Certificate.ThresholdTree
