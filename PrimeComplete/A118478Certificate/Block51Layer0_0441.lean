import PrimeComplete.A118478Certificate.Block51Chunk3528
import PrimeComplete.A118478Certificate.Block51Chunk3529
import PrimeComplete.A118478Certificate.Block51Chunk3530
import PrimeComplete.A118478Certificate.Block51Chunk3531
import PrimeComplete.A118478Certificate.Block51Chunk3532
import PrimeComplete.A118478Certificate.Block51Chunk3533
import PrimeComplete.A118478Certificate.Block51Chunk3534
import PrimeComplete.A118478Certificate.Block51Chunk3535

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0441 : IndexChecks block51Primes (2^183) block51Pre block51Post 7056 7072 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7056 (7056+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3528
  · exact block51_chunk3529
  · exact block51_chunk3530
  · exact block51_chunk3531
  · exact block51_chunk3532
  · exact block51_chunk3533
  · exact block51_chunk3534
  · exact block51_chunk3535

end PrimeComplete.A118478Certificate.ThresholdTree
