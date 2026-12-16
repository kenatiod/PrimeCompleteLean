import PrimeComplete.A118478Certificate.Block51Chunk3056
import PrimeComplete.A118478Certificate.Block51Chunk3057
import PrimeComplete.A118478Certificate.Block51Chunk3058
import PrimeComplete.A118478Certificate.Block51Chunk3059
import PrimeComplete.A118478Certificate.Block51Chunk3060
import PrimeComplete.A118478Certificate.Block51Chunk3061
import PrimeComplete.A118478Certificate.Block51Chunk3062
import PrimeComplete.A118478Certificate.Block51Chunk3063

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0382 : IndexChecks block51Primes (2^183) block51Pre block51Post 6112 6128 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6112 (6112+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3056
  · exact block51_chunk3057
  · exact block51_chunk3058
  · exact block51_chunk3059
  · exact block51_chunk3060
  · exact block51_chunk3061
  · exact block51_chunk3062
  · exact block51_chunk3063

end PrimeComplete.A118478Certificate.ThresholdTree
