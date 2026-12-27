import PrimeComplete.A118478Certificate.Block51Chunk1160
import PrimeComplete.A118478Certificate.Block51Chunk1161
import PrimeComplete.A118478Certificate.Block51Chunk1162
import PrimeComplete.A118478Certificate.Block51Chunk1163
import PrimeComplete.A118478Certificate.Block51Chunk1164
import PrimeComplete.A118478Certificate.Block51Chunk1165
import PrimeComplete.A118478Certificate.Block51Chunk1166
import PrimeComplete.A118478Certificate.Block51Chunk1167

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0145 : IndexChecks block51Primes (2^183) block51Pre block51Post 2320 2336 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2320 (2320+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1160
  · exact block51_chunk1161
  · exact block51_chunk1162
  · exact block51_chunk1163
  · exact block51_chunk1164
  · exact block51_chunk1165
  · exact block51_chunk1166
  · exact block51_chunk1167

end PrimeComplete.A118478Certificate.ThresholdTree
