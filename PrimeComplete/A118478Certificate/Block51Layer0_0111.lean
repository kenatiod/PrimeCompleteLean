import PrimeComplete.A118478Certificate.Block51Chunk0888
import PrimeComplete.A118478Certificate.Block51Chunk0889
import PrimeComplete.A118478Certificate.Block51Chunk0890
import PrimeComplete.A118478Certificate.Block51Chunk0891
import PrimeComplete.A118478Certificate.Block51Chunk0892
import PrimeComplete.A118478Certificate.Block51Chunk0893
import PrimeComplete.A118478Certificate.Block51Chunk0894
import PrimeComplete.A118478Certificate.Block51Chunk0895

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0111 : IndexChecks block51Primes (2^183) block51Pre block51Post 1776 1792 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1776 (1776+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0888
  · exact block51_chunk0889
  · exact block51_chunk0890
  · exact block51_chunk0891
  · exact block51_chunk0892
  · exact block51_chunk0893
  · exact block51_chunk0894
  · exact block51_chunk0895

end PrimeComplete.A118478Certificate.ThresholdTree
