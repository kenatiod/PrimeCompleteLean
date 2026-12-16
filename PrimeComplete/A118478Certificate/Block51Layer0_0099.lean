import PrimeComplete.A118478Certificate.Block51Chunk0792
import PrimeComplete.A118478Certificate.Block51Chunk0793
import PrimeComplete.A118478Certificate.Block51Chunk0794
import PrimeComplete.A118478Certificate.Block51Chunk0795
import PrimeComplete.A118478Certificate.Block51Chunk0796
import PrimeComplete.A118478Certificate.Block51Chunk0797
import PrimeComplete.A118478Certificate.Block51Chunk0798
import PrimeComplete.A118478Certificate.Block51Chunk0799

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0099 : IndexChecks block51Primes (2^183) block51Pre block51Post 1584 1600 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1584 (1584+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0792
  · exact block51_chunk0793
  · exact block51_chunk0794
  · exact block51_chunk0795
  · exact block51_chunk0796
  · exact block51_chunk0797
  · exact block51_chunk0798
  · exact block51_chunk0799

end PrimeComplete.A118478Certificate.ThresholdTree
