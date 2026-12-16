import PrimeComplete.A118478Certificate.Block51Chunk0232
import PrimeComplete.A118478Certificate.Block51Chunk0233
import PrimeComplete.A118478Certificate.Block51Chunk0234
import PrimeComplete.A118478Certificate.Block51Chunk0235
import PrimeComplete.A118478Certificate.Block51Chunk0236
import PrimeComplete.A118478Certificate.Block51Chunk0237
import PrimeComplete.A118478Certificate.Block51Chunk0238
import PrimeComplete.A118478Certificate.Block51Chunk0239

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0029 : IndexChecks block51Primes (2^183) block51Pre block51Post 464 480 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 464 (464+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0232
  · exact block51_chunk0233
  · exact block51_chunk0234
  · exact block51_chunk0235
  · exact block51_chunk0236
  · exact block51_chunk0237
  · exact block51_chunk0238
  · exact block51_chunk0239

end PrimeComplete.A118478Certificate.ThresholdTree
