import PrimeComplete.A118478Certificate.Block51Chunk0344
import PrimeComplete.A118478Certificate.Block51Chunk0345
import PrimeComplete.A118478Certificate.Block51Chunk0346
import PrimeComplete.A118478Certificate.Block51Chunk0347
import PrimeComplete.A118478Certificate.Block51Chunk0348
import PrimeComplete.A118478Certificate.Block51Chunk0349
import PrimeComplete.A118478Certificate.Block51Chunk0350
import PrimeComplete.A118478Certificate.Block51Chunk0351

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0043 : IndexChecks block51Primes (2^183) block51Pre block51Post 688 704 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 688 (688+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0344
  · exact block51_chunk0345
  · exact block51_chunk0346
  · exact block51_chunk0347
  · exact block51_chunk0348
  · exact block51_chunk0349
  · exact block51_chunk0350
  · exact block51_chunk0351

end PrimeComplete.A118478Certificate.ThresholdTree
