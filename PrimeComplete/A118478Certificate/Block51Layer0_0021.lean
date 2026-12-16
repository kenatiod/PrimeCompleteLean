import PrimeComplete.A118478Certificate.Block51Chunk0168
import PrimeComplete.A118478Certificate.Block51Chunk0169
import PrimeComplete.A118478Certificate.Block51Chunk0170
import PrimeComplete.A118478Certificate.Block51Chunk0171
import PrimeComplete.A118478Certificate.Block51Chunk0172
import PrimeComplete.A118478Certificate.Block51Chunk0173
import PrimeComplete.A118478Certificate.Block51Chunk0174
import PrimeComplete.A118478Certificate.Block51Chunk0175

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0021 : IndexChecks block51Primes (2^183) block51Pre block51Post 336 352 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 336 (336+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0168
  · exact block51_chunk0169
  · exact block51_chunk0170
  · exact block51_chunk0171
  · exact block51_chunk0172
  · exact block51_chunk0173
  · exact block51_chunk0174
  · exact block51_chunk0175

end PrimeComplete.A118478Certificate.ThresholdTree
