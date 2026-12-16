import PrimeComplete.A118478Certificate.Block51Chunk1248
import PrimeComplete.A118478Certificate.Block51Chunk1249
import PrimeComplete.A118478Certificate.Block51Chunk1250
import PrimeComplete.A118478Certificate.Block51Chunk1251
import PrimeComplete.A118478Certificate.Block51Chunk1252
import PrimeComplete.A118478Certificate.Block51Chunk1253
import PrimeComplete.A118478Certificate.Block51Chunk1254
import PrimeComplete.A118478Certificate.Block51Chunk1255

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0156 : IndexChecks block51Primes (2^183) block51Pre block51Post 2496 2512 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2496 (2496+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1248
  · exact block51_chunk1249
  · exact block51_chunk1250
  · exact block51_chunk1251
  · exact block51_chunk1252
  · exact block51_chunk1253
  · exact block51_chunk1254
  · exact block51_chunk1255

end PrimeComplete.A118478Certificate.ThresholdTree
