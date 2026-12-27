import PrimeComplete.A118478Certificate.Block51Chunk1352
import PrimeComplete.A118478Certificate.Block51Chunk1353
import PrimeComplete.A118478Certificate.Block51Chunk1354
import PrimeComplete.A118478Certificate.Block51Chunk1355
import PrimeComplete.A118478Certificate.Block51Chunk1356
import PrimeComplete.A118478Certificate.Block51Chunk1357
import PrimeComplete.A118478Certificate.Block51Chunk1358
import PrimeComplete.A118478Certificate.Block51Chunk1359

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0169 : IndexChecks block51Primes (2^183) block51Pre block51Post 2704 2720 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2704 (2704+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1352
  · exact block51_chunk1353
  · exact block51_chunk1354
  · exact block51_chunk1355
  · exact block51_chunk1356
  · exact block51_chunk1357
  · exact block51_chunk1358
  · exact block51_chunk1359

end PrimeComplete.A118478Certificate.ThresholdTree
