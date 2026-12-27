import PrimeComplete.A118478Certificate.Block51Chunk3088
import PrimeComplete.A118478Certificate.Block51Chunk3089
import PrimeComplete.A118478Certificate.Block51Chunk3090
import PrimeComplete.A118478Certificate.Block51Chunk3091
import PrimeComplete.A118478Certificate.Block51Chunk3092
import PrimeComplete.A118478Certificate.Block51Chunk3093
import PrimeComplete.A118478Certificate.Block51Chunk3094
import PrimeComplete.A118478Certificate.Block51Chunk3095

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0386 : IndexChecks block51Primes (2^183) block51Pre block51Post 6176 6192 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6176 (6176+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3088
  · exact block51_chunk3089
  · exact block51_chunk3090
  · exact block51_chunk3091
  · exact block51_chunk3092
  · exact block51_chunk3093
  · exact block51_chunk3094
  · exact block51_chunk3095

end PrimeComplete.A118478Certificate.ThresholdTree
