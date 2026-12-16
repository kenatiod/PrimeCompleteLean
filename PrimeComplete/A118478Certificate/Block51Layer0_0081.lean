import PrimeComplete.A118478Certificate.Block51Chunk0648
import PrimeComplete.A118478Certificate.Block51Chunk0649
import PrimeComplete.A118478Certificate.Block51Chunk0650
import PrimeComplete.A118478Certificate.Block51Chunk0651
import PrimeComplete.A118478Certificate.Block51Chunk0652
import PrimeComplete.A118478Certificate.Block51Chunk0653
import PrimeComplete.A118478Certificate.Block51Chunk0654
import PrimeComplete.A118478Certificate.Block51Chunk0655

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0081 : IndexChecks block51Primes (2^183) block51Pre block51Post 1296 1312 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1296 (1296+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0648
  · exact block51_chunk0649
  · exact block51_chunk0650
  · exact block51_chunk0651
  · exact block51_chunk0652
  · exact block51_chunk0653
  · exact block51_chunk0654
  · exact block51_chunk0655

end PrimeComplete.A118478Certificate.ThresholdTree
