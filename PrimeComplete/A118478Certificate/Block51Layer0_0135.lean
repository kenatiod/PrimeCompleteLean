import PrimeComplete.A118478Certificate.Block51Chunk1080
import PrimeComplete.A118478Certificate.Block51Chunk1081
import PrimeComplete.A118478Certificate.Block51Chunk1082
import PrimeComplete.A118478Certificate.Block51Chunk1083
import PrimeComplete.A118478Certificate.Block51Chunk1084
import PrimeComplete.A118478Certificate.Block51Chunk1085
import PrimeComplete.A118478Certificate.Block51Chunk1086
import PrimeComplete.A118478Certificate.Block51Chunk1087

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0135 : IndexChecks block51Primes (2^183) block51Pre block51Post 2160 2176 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2160 (2160+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1080
  · exact block51_chunk1081
  · exact block51_chunk1082
  · exact block51_chunk1083
  · exact block51_chunk1084
  · exact block51_chunk1085
  · exact block51_chunk1086
  · exact block51_chunk1087

end PrimeComplete.A118478Certificate.ThresholdTree
