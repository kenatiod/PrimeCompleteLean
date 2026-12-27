import PrimeComplete.A118478Certificate.Block51Chunk2336
import PrimeComplete.A118478Certificate.Block51Chunk2337
import PrimeComplete.A118478Certificate.Block51Chunk2338
import PrimeComplete.A118478Certificate.Block51Chunk2339
import PrimeComplete.A118478Certificate.Block51Chunk2340
import PrimeComplete.A118478Certificate.Block51Chunk2341
import PrimeComplete.A118478Certificate.Block51Chunk2342
import PrimeComplete.A118478Certificate.Block51Chunk2343

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0292 : IndexChecks block51Primes (2^183) block51Pre block51Post 4672 4688 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4672 (4672+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2336
  · exact block51_chunk2337
  · exact block51_chunk2338
  · exact block51_chunk2339
  · exact block51_chunk2340
  · exact block51_chunk2341
  · exact block51_chunk2342
  · exact block51_chunk2343

end PrimeComplete.A118478Certificate.ThresholdTree
