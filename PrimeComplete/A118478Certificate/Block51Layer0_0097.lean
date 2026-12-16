import PrimeComplete.A118478Certificate.Block51Chunk0776
import PrimeComplete.A118478Certificate.Block51Chunk0777
import PrimeComplete.A118478Certificate.Block51Chunk0778
import PrimeComplete.A118478Certificate.Block51Chunk0779
import PrimeComplete.A118478Certificate.Block51Chunk0780
import PrimeComplete.A118478Certificate.Block51Chunk0781
import PrimeComplete.A118478Certificate.Block51Chunk0782
import PrimeComplete.A118478Certificate.Block51Chunk0783

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0097 : IndexChecks block51Primes (2^183) block51Pre block51Post 1552 1568 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1552 (1552+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0776
  · exact block51_chunk0777
  · exact block51_chunk0778
  · exact block51_chunk0779
  · exact block51_chunk0780
  · exact block51_chunk0781
  · exact block51_chunk0782
  · exact block51_chunk0783

end PrimeComplete.A118478Certificate.ThresholdTree
