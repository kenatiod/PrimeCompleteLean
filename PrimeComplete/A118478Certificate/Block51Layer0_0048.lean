import PrimeComplete.A118478Certificate.Block51Chunk0384
import PrimeComplete.A118478Certificate.Block51Chunk0385
import PrimeComplete.A118478Certificate.Block51Chunk0386
import PrimeComplete.A118478Certificate.Block51Chunk0387
import PrimeComplete.A118478Certificate.Block51Chunk0388
import PrimeComplete.A118478Certificate.Block51Chunk0389
import PrimeComplete.A118478Certificate.Block51Chunk0390
import PrimeComplete.A118478Certificate.Block51Chunk0391

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0048 : IndexChecks block51Primes (2^183) block51Pre block51Post 768 784 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 768 (768+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0384
  · exact block51_chunk0385
  · exact block51_chunk0386
  · exact block51_chunk0387
  · exact block51_chunk0388
  · exact block51_chunk0389
  · exact block51_chunk0390
  · exact block51_chunk0391

end PrimeComplete.A118478Certificate.ThresholdTree
