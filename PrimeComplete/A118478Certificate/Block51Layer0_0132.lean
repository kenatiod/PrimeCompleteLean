import PrimeComplete.A118478Certificate.Block51Chunk1056
import PrimeComplete.A118478Certificate.Block51Chunk1057
import PrimeComplete.A118478Certificate.Block51Chunk1058
import PrimeComplete.A118478Certificate.Block51Chunk1059
import PrimeComplete.A118478Certificate.Block51Chunk1060
import PrimeComplete.A118478Certificate.Block51Chunk1061
import PrimeComplete.A118478Certificate.Block51Chunk1062
import PrimeComplete.A118478Certificate.Block51Chunk1063

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0132 : IndexChecks block51Primes (2^183) block51Pre block51Post 2112 2128 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2112 (2112+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1056
  · exact block51_chunk1057
  · exact block51_chunk1058
  · exact block51_chunk1059
  · exact block51_chunk1060
  · exact block51_chunk1061
  · exact block51_chunk1062
  · exact block51_chunk1063

end PrimeComplete.A118478Certificate.ThresholdTree
