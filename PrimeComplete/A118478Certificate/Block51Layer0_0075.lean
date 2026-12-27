import PrimeComplete.A118478Certificate.Block51Chunk0600
import PrimeComplete.A118478Certificate.Block51Chunk0601
import PrimeComplete.A118478Certificate.Block51Chunk0602
import PrimeComplete.A118478Certificate.Block51Chunk0603
import PrimeComplete.A118478Certificate.Block51Chunk0604
import PrimeComplete.A118478Certificate.Block51Chunk0605
import PrimeComplete.A118478Certificate.Block51Chunk0606
import PrimeComplete.A118478Certificate.Block51Chunk0607

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0075 : IndexChecks block51Primes (2^183) block51Pre block51Post 1200 1216 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1200 (1200+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0600
  · exact block51_chunk0601
  · exact block51_chunk0602
  · exact block51_chunk0603
  · exact block51_chunk0604
  · exact block51_chunk0605
  · exact block51_chunk0606
  · exact block51_chunk0607

end PrimeComplete.A118478Certificate.ThresholdTree
