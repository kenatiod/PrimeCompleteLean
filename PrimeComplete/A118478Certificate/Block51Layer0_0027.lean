import PrimeComplete.A118478Certificate.Block51Chunk0216
import PrimeComplete.A118478Certificate.Block51Chunk0217
import PrimeComplete.A118478Certificate.Block51Chunk0218
import PrimeComplete.A118478Certificate.Block51Chunk0219
import PrimeComplete.A118478Certificate.Block51Chunk0220
import PrimeComplete.A118478Certificate.Block51Chunk0221
import PrimeComplete.A118478Certificate.Block51Chunk0222
import PrimeComplete.A118478Certificate.Block51Chunk0223

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0027 : IndexChecks block51Primes (2^183) block51Pre block51Post 432 448 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 432 (432+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0216
  · exact block51_chunk0217
  · exact block51_chunk0218
  · exact block51_chunk0219
  · exact block51_chunk0220
  · exact block51_chunk0221
  · exact block51_chunk0222
  · exact block51_chunk0223

end PrimeComplete.A118478Certificate.ThresholdTree
