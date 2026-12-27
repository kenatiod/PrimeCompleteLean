import PrimeComplete.A118478Certificate.Block51Chunk1232
import PrimeComplete.A118478Certificate.Block51Chunk1233
import PrimeComplete.A118478Certificate.Block51Chunk1234
import PrimeComplete.A118478Certificate.Block51Chunk1235
import PrimeComplete.A118478Certificate.Block51Chunk1236
import PrimeComplete.A118478Certificate.Block51Chunk1237
import PrimeComplete.A118478Certificate.Block51Chunk1238
import PrimeComplete.A118478Certificate.Block51Chunk1239

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0154 : IndexChecks block51Primes (2^183) block51Pre block51Post 2464 2480 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2464 (2464+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1232
  · exact block51_chunk1233
  · exact block51_chunk1234
  · exact block51_chunk1235
  · exact block51_chunk1236
  · exact block51_chunk1237
  · exact block51_chunk1238
  · exact block51_chunk1239

end PrimeComplete.A118478Certificate.ThresholdTree
