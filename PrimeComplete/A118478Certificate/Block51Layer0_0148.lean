import PrimeComplete.A118478Certificate.Block51Chunk1184
import PrimeComplete.A118478Certificate.Block51Chunk1185
import PrimeComplete.A118478Certificate.Block51Chunk1186
import PrimeComplete.A118478Certificate.Block51Chunk1187
import PrimeComplete.A118478Certificate.Block51Chunk1188
import PrimeComplete.A118478Certificate.Block51Chunk1189
import PrimeComplete.A118478Certificate.Block51Chunk1190
import PrimeComplete.A118478Certificate.Block51Chunk1191

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0148 : IndexChecks block51Primes (2^183) block51Pre block51Post 2368 2384 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2368 (2368+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1184
  · exact block51_chunk1185
  · exact block51_chunk1186
  · exact block51_chunk1187
  · exact block51_chunk1188
  · exact block51_chunk1189
  · exact block51_chunk1190
  · exact block51_chunk1191

end PrimeComplete.A118478Certificate.ThresholdTree
