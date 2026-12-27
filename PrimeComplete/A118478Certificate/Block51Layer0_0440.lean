import PrimeComplete.A118478Certificate.Block51Chunk3520
import PrimeComplete.A118478Certificate.Block51Chunk3521
import PrimeComplete.A118478Certificate.Block51Chunk3522
import PrimeComplete.A118478Certificate.Block51Chunk3523
import PrimeComplete.A118478Certificate.Block51Chunk3524
import PrimeComplete.A118478Certificate.Block51Chunk3525
import PrimeComplete.A118478Certificate.Block51Chunk3526
import PrimeComplete.A118478Certificate.Block51Chunk3527

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0440 : IndexChecks block51Primes (2^183) block51Pre block51Post 7040 7056 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7040 (7040+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3520
  · exact block51_chunk3521
  · exact block51_chunk3522
  · exact block51_chunk3523
  · exact block51_chunk3524
  · exact block51_chunk3525
  · exact block51_chunk3526
  · exact block51_chunk3527

end PrimeComplete.A118478Certificate.ThresholdTree
