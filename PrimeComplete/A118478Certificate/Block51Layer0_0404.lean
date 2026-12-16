import PrimeComplete.A118478Certificate.Block51Chunk3232
import PrimeComplete.A118478Certificate.Block51Chunk3233
import PrimeComplete.A118478Certificate.Block51Chunk3234
import PrimeComplete.A118478Certificate.Block51Chunk3235
import PrimeComplete.A118478Certificate.Block51Chunk3236
import PrimeComplete.A118478Certificate.Block51Chunk3237
import PrimeComplete.A118478Certificate.Block51Chunk3238
import PrimeComplete.A118478Certificate.Block51Chunk3239

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0404 : IndexChecks block51Primes (2^183) block51Pre block51Post 6464 6480 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6464 (6464+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3232
  · exact block51_chunk3233
  · exact block51_chunk3234
  · exact block51_chunk3235
  · exact block51_chunk3236
  · exact block51_chunk3237
  · exact block51_chunk3238
  · exact block51_chunk3239

end PrimeComplete.A118478Certificate.ThresholdTree
