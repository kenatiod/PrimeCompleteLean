import PrimeComplete.A118478Certificate.Block51Chunk3216
import PrimeComplete.A118478Certificate.Block51Chunk3217
import PrimeComplete.A118478Certificate.Block51Chunk3218
import PrimeComplete.A118478Certificate.Block51Chunk3219
import PrimeComplete.A118478Certificate.Block51Chunk3220
import PrimeComplete.A118478Certificate.Block51Chunk3221
import PrimeComplete.A118478Certificate.Block51Chunk3222
import PrimeComplete.A118478Certificate.Block51Chunk3223

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0402 : IndexChecks block51Primes (2^183) block51Pre block51Post 6432 6448 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6432 (6432+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3216
  · exact block51_chunk3217
  · exact block51_chunk3218
  · exact block51_chunk3219
  · exact block51_chunk3220
  · exact block51_chunk3221
  · exact block51_chunk3222
  · exact block51_chunk3223

end PrimeComplete.A118478Certificate.ThresholdTree
