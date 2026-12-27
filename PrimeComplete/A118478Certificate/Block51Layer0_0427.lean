import PrimeComplete.A118478Certificate.Block51Chunk3416
import PrimeComplete.A118478Certificate.Block51Chunk3417
import PrimeComplete.A118478Certificate.Block51Chunk3418
import PrimeComplete.A118478Certificate.Block51Chunk3419
import PrimeComplete.A118478Certificate.Block51Chunk3420
import PrimeComplete.A118478Certificate.Block51Chunk3421
import PrimeComplete.A118478Certificate.Block51Chunk3422
import PrimeComplete.A118478Certificate.Block51Chunk3423

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0427 : IndexChecks block51Primes (2^183) block51Pre block51Post 6832 6848 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6832 (6832+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3416
  · exact block51_chunk3417
  · exact block51_chunk3418
  · exact block51_chunk3419
  · exact block51_chunk3420
  · exact block51_chunk3421
  · exact block51_chunk3422
  · exact block51_chunk3423

end PrimeComplete.A118478Certificate.ThresholdTree
