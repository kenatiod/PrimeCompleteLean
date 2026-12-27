import PrimeComplete.A118478Certificate.Block51Chunk0928
import PrimeComplete.A118478Certificate.Block51Chunk0929
import PrimeComplete.A118478Certificate.Block51Chunk0930
import PrimeComplete.A118478Certificate.Block51Chunk0931
import PrimeComplete.A118478Certificate.Block51Chunk0932
import PrimeComplete.A118478Certificate.Block51Chunk0933
import PrimeComplete.A118478Certificate.Block51Chunk0934
import PrimeComplete.A118478Certificate.Block51Chunk0935

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0116 : IndexChecks block51Primes (2^183) block51Pre block51Post 1856 1872 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1856 (1856+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0928
  · exact block51_chunk0929
  · exact block51_chunk0930
  · exact block51_chunk0931
  · exact block51_chunk0932
  · exact block51_chunk0933
  · exact block51_chunk0934
  · exact block51_chunk0935

end PrimeComplete.A118478Certificate.ThresholdTree
