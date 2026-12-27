import PrimeComplete.A118478Certificate.Block51Chunk0048
import PrimeComplete.A118478Certificate.Block51Chunk0049
import PrimeComplete.A118478Certificate.Block51Chunk0050
import PrimeComplete.A118478Certificate.Block51Chunk0051
import PrimeComplete.A118478Certificate.Block51Chunk0052
import PrimeComplete.A118478Certificate.Block51Chunk0053
import PrimeComplete.A118478Certificate.Block51Chunk0054
import PrimeComplete.A118478Certificate.Block51Chunk0055

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0006 : IndexChecks block51Primes (2^183) block51Pre block51Post 96 112 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 96 (96+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0048
  · exact block51_chunk0049
  · exact block51_chunk0050
  · exact block51_chunk0051
  · exact block51_chunk0052
  · exact block51_chunk0053
  · exact block51_chunk0054
  · exact block51_chunk0055

end PrimeComplete.A118478Certificate.ThresholdTree
