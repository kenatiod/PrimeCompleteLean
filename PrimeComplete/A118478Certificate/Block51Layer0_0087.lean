import PrimeComplete.A118478Certificate.Block51Chunk0696
import PrimeComplete.A118478Certificate.Block51Chunk0697
import PrimeComplete.A118478Certificate.Block51Chunk0698
import PrimeComplete.A118478Certificate.Block51Chunk0699
import PrimeComplete.A118478Certificate.Block51Chunk0700
import PrimeComplete.A118478Certificate.Block51Chunk0701
import PrimeComplete.A118478Certificate.Block51Chunk0702
import PrimeComplete.A118478Certificate.Block51Chunk0703

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0087 : IndexChecks block51Primes (2^183) block51Pre block51Post 1392 1408 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1392 (1392+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0696
  · exact block51_chunk0697
  · exact block51_chunk0698
  · exact block51_chunk0699
  · exact block51_chunk0700
  · exact block51_chunk0701
  · exact block51_chunk0702
  · exact block51_chunk0703

end PrimeComplete.A118478Certificate.ThresholdTree
