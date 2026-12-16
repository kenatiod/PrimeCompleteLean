import PrimeComplete.A118478Certificate.Block51Chunk0184
import PrimeComplete.A118478Certificate.Block51Chunk0185
import PrimeComplete.A118478Certificate.Block51Chunk0186
import PrimeComplete.A118478Certificate.Block51Chunk0187
import PrimeComplete.A118478Certificate.Block51Chunk0188
import PrimeComplete.A118478Certificate.Block51Chunk0189
import PrimeComplete.A118478Certificate.Block51Chunk0190
import PrimeComplete.A118478Certificate.Block51Chunk0191

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0023 : IndexChecks block51Primes (2^183) block51Pre block51Post 368 384 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 368 (368+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0184
  · exact block51_chunk0185
  · exact block51_chunk0186
  · exact block51_chunk0187
  · exact block51_chunk0188
  · exact block51_chunk0189
  · exact block51_chunk0190
  · exact block51_chunk0191

end PrimeComplete.A118478Certificate.ThresholdTree
