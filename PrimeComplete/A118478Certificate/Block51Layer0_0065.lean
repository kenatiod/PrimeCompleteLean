import PrimeComplete.A118478Certificate.Block51Chunk0520
import PrimeComplete.A118478Certificate.Block51Chunk0521
import PrimeComplete.A118478Certificate.Block51Chunk0522
import PrimeComplete.A118478Certificate.Block51Chunk0523
import PrimeComplete.A118478Certificate.Block51Chunk0524
import PrimeComplete.A118478Certificate.Block51Chunk0525
import PrimeComplete.A118478Certificate.Block51Chunk0526
import PrimeComplete.A118478Certificate.Block51Chunk0527

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0065 : IndexChecks block51Primes (2^183) block51Pre block51Post 1040 1056 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1040 (1040+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0520
  · exact block51_chunk0521
  · exact block51_chunk0522
  · exact block51_chunk0523
  · exact block51_chunk0524
  · exact block51_chunk0525
  · exact block51_chunk0526
  · exact block51_chunk0527

end PrimeComplete.A118478Certificate.ThresholdTree
