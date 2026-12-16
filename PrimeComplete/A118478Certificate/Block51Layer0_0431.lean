import PrimeComplete.A118478Certificate.Block51Chunk3448
import PrimeComplete.A118478Certificate.Block51Chunk3449
import PrimeComplete.A118478Certificate.Block51Chunk3450
import PrimeComplete.A118478Certificate.Block51Chunk3451
import PrimeComplete.A118478Certificate.Block51Chunk3452
import PrimeComplete.A118478Certificate.Block51Chunk3453
import PrimeComplete.A118478Certificate.Block51Chunk3454
import PrimeComplete.A118478Certificate.Block51Chunk3455

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0431 : IndexChecks block51Primes (2^183) block51Pre block51Post 6896 6912 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6896 (6896+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3448
  · exact block51_chunk3449
  · exact block51_chunk3450
  · exact block51_chunk3451
  · exact block51_chunk3452
  · exact block51_chunk3453
  · exact block51_chunk3454
  · exact block51_chunk3455

end PrimeComplete.A118478Certificate.ThresholdTree
