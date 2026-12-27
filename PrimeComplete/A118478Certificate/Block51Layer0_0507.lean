import PrimeComplete.A118478Certificate.Block51Chunk4056
import PrimeComplete.A118478Certificate.Block51Chunk4057
import PrimeComplete.A118478Certificate.Block51Chunk4058
import PrimeComplete.A118478Certificate.Block51Chunk4059
import PrimeComplete.A118478Certificate.Block51Chunk4060
import PrimeComplete.A118478Certificate.Block51Chunk4061
import PrimeComplete.A118478Certificate.Block51Chunk4062
import PrimeComplete.A118478Certificate.Block51Chunk4063

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0507 : IndexChecks block51Primes (2^183) block51Pre block51Post 8112 8128 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 8112 (8112+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk4056
  · exact block51_chunk4057
  · exact block51_chunk4058
  · exact block51_chunk4059
  · exact block51_chunk4060
  · exact block51_chunk4061
  · exact block51_chunk4062
  · exact block51_chunk4063

end PrimeComplete.A118478Certificate.ThresholdTree
