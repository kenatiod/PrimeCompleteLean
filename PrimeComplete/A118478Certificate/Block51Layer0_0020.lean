import PrimeComplete.A118478Certificate.Block51Chunk0160
import PrimeComplete.A118478Certificate.Block51Chunk0161
import PrimeComplete.A118478Certificate.Block51Chunk0162
import PrimeComplete.A118478Certificate.Block51Chunk0163
import PrimeComplete.A118478Certificate.Block51Chunk0164
import PrimeComplete.A118478Certificate.Block51Chunk0165
import PrimeComplete.A118478Certificate.Block51Chunk0166
import PrimeComplete.A118478Certificate.Block51Chunk0167

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0020 : IndexChecks block51Primes (2^183) block51Pre block51Post 320 336 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 320 (320+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0160
  · exact block51_chunk0161
  · exact block51_chunk0162
  · exact block51_chunk0163
  · exact block51_chunk0164
  · exact block51_chunk0165
  · exact block51_chunk0166
  · exact block51_chunk0167

end PrimeComplete.A118478Certificate.ThresholdTree
