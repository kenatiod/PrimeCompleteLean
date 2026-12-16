import PrimeComplete.A118478Certificate.Block51Chunk3472
import PrimeComplete.A118478Certificate.Block51Chunk3473
import PrimeComplete.A118478Certificate.Block51Chunk3474
import PrimeComplete.A118478Certificate.Block51Chunk3475
import PrimeComplete.A118478Certificate.Block51Chunk3476
import PrimeComplete.A118478Certificate.Block51Chunk3477
import PrimeComplete.A118478Certificate.Block51Chunk3478
import PrimeComplete.A118478Certificate.Block51Chunk3479

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0434 : IndexChecks block51Primes (2^183) block51Pre block51Post 6944 6960 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6944 (6944+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3472
  · exact block51_chunk3473
  · exact block51_chunk3474
  · exact block51_chunk3475
  · exact block51_chunk3476
  · exact block51_chunk3477
  · exact block51_chunk3478
  · exact block51_chunk3479

end PrimeComplete.A118478Certificate.ThresholdTree
