import PrimeComplete.A118478Certificate.Block51Chunk0944
import PrimeComplete.A118478Certificate.Block51Chunk0945
import PrimeComplete.A118478Certificate.Block51Chunk0946
import PrimeComplete.A118478Certificate.Block51Chunk0947
import PrimeComplete.A118478Certificate.Block51Chunk0948
import PrimeComplete.A118478Certificate.Block51Chunk0949
import PrimeComplete.A118478Certificate.Block51Chunk0950
import PrimeComplete.A118478Certificate.Block51Chunk0951

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0118 : IndexChecks block51Primes (2^183) block51Pre block51Post 1888 1904 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1888 (1888+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0944
  · exact block51_chunk0945
  · exact block51_chunk0946
  · exact block51_chunk0947
  · exact block51_chunk0948
  · exact block51_chunk0949
  · exact block51_chunk0950
  · exact block51_chunk0951

end PrimeComplete.A118478Certificate.ThresholdTree
