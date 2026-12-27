import PrimeComplete.A118478Certificate.Block51Chunk3392
import PrimeComplete.A118478Certificate.Block51Chunk3393
import PrimeComplete.A118478Certificate.Block51Chunk3394
import PrimeComplete.A118478Certificate.Block51Chunk3395
import PrimeComplete.A118478Certificate.Block51Chunk3396
import PrimeComplete.A118478Certificate.Block51Chunk3397
import PrimeComplete.A118478Certificate.Block51Chunk3398
import PrimeComplete.A118478Certificate.Block51Chunk3399

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0424 : IndexChecks block51Primes (2^183) block51Pre block51Post 6784 6800 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6784 (6784+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3392
  · exact block51_chunk3393
  · exact block51_chunk3394
  · exact block51_chunk3395
  · exact block51_chunk3396
  · exact block51_chunk3397
  · exact block51_chunk3398
  · exact block51_chunk3399

end PrimeComplete.A118478Certificate.ThresholdTree
