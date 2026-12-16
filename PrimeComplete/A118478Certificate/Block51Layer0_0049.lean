import PrimeComplete.A118478Certificate.Block51Chunk0392
import PrimeComplete.A118478Certificate.Block51Chunk0393
import PrimeComplete.A118478Certificate.Block51Chunk0394
import PrimeComplete.A118478Certificate.Block51Chunk0395
import PrimeComplete.A118478Certificate.Block51Chunk0396
import PrimeComplete.A118478Certificate.Block51Chunk0397
import PrimeComplete.A118478Certificate.Block51Chunk0398
import PrimeComplete.A118478Certificate.Block51Chunk0399

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0049 : IndexChecks block51Primes (2^183) block51Pre block51Post 784 800 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 784 (784+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0392
  · exact block51_chunk0393
  · exact block51_chunk0394
  · exact block51_chunk0395
  · exact block51_chunk0396
  · exact block51_chunk0397
  · exact block51_chunk0398
  · exact block51_chunk0399

end PrimeComplete.A118478Certificate.ThresholdTree
