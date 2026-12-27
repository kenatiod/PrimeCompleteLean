import PrimeComplete.A118478Certificate.Block51Chunk2080
import PrimeComplete.A118478Certificate.Block51Chunk2081
import PrimeComplete.A118478Certificate.Block51Chunk2082
import PrimeComplete.A118478Certificate.Block51Chunk2083
import PrimeComplete.A118478Certificate.Block51Chunk2084
import PrimeComplete.A118478Certificate.Block51Chunk2085
import PrimeComplete.A118478Certificate.Block51Chunk2086
import PrimeComplete.A118478Certificate.Block51Chunk2087

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0260 : IndexChecks block51Primes (2^183) block51Pre block51Post 4160 4176 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4160 (4160+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2080
  · exact block51_chunk2081
  · exact block51_chunk2082
  · exact block51_chunk2083
  · exact block51_chunk2084
  · exact block51_chunk2085
  · exact block51_chunk2086
  · exact block51_chunk2087

end PrimeComplete.A118478Certificate.ThresholdTree
