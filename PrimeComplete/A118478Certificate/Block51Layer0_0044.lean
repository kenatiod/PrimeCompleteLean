import PrimeComplete.A118478Certificate.Block51Chunk0352
import PrimeComplete.A118478Certificate.Block51Chunk0353
import PrimeComplete.A118478Certificate.Block51Chunk0354
import PrimeComplete.A118478Certificate.Block51Chunk0355
import PrimeComplete.A118478Certificate.Block51Chunk0356
import PrimeComplete.A118478Certificate.Block51Chunk0357
import PrimeComplete.A118478Certificate.Block51Chunk0358
import PrimeComplete.A118478Certificate.Block51Chunk0359

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0044 : IndexChecks block51Primes (2^183) block51Pre block51Post 704 720 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 704 (704+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0352
  · exact block51_chunk0353
  · exact block51_chunk0354
  · exact block51_chunk0355
  · exact block51_chunk0356
  · exact block51_chunk0357
  · exact block51_chunk0358
  · exact block51_chunk0359

end PrimeComplete.A118478Certificate.ThresholdTree
