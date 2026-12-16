import PrimeComplete.A118478Certificate.Block51Chunk3064
import PrimeComplete.A118478Certificate.Block51Chunk3065
import PrimeComplete.A118478Certificate.Block51Chunk3066
import PrimeComplete.A118478Certificate.Block51Chunk3067
import PrimeComplete.A118478Certificate.Block51Chunk3068
import PrimeComplete.A118478Certificate.Block51Chunk3069
import PrimeComplete.A118478Certificate.Block51Chunk3070
import PrimeComplete.A118478Certificate.Block51Chunk3071

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0383 : IndexChecks block51Primes (2^183) block51Pre block51Post 6128 6144 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6128 (6128+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3064
  · exact block51_chunk3065
  · exact block51_chunk3066
  · exact block51_chunk3067
  · exact block51_chunk3068
  · exact block51_chunk3069
  · exact block51_chunk3070
  · exact block51_chunk3071

end PrimeComplete.A118478Certificate.ThresholdTree
