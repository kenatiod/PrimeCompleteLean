import PrimeComplete.A118478Certificate.Block51Chunk0176
import PrimeComplete.A118478Certificate.Block51Chunk0177
import PrimeComplete.A118478Certificate.Block51Chunk0178
import PrimeComplete.A118478Certificate.Block51Chunk0179
import PrimeComplete.A118478Certificate.Block51Chunk0180
import PrimeComplete.A118478Certificate.Block51Chunk0181
import PrimeComplete.A118478Certificate.Block51Chunk0182
import PrimeComplete.A118478Certificate.Block51Chunk0183

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0022 : IndexChecks block51Primes (2^183) block51Pre block51Post 352 368 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 352 (352+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0176
  · exact block51_chunk0177
  · exact block51_chunk0178
  · exact block51_chunk0179
  · exact block51_chunk0180
  · exact block51_chunk0181
  · exact block51_chunk0182
  · exact block51_chunk0183

end PrimeComplete.A118478Certificate.ThresholdTree
