import PrimeComplete.A118478Certificate.Block51Chunk0912
import PrimeComplete.A118478Certificate.Block51Chunk0913
import PrimeComplete.A118478Certificate.Block51Chunk0914
import PrimeComplete.A118478Certificate.Block51Chunk0915
import PrimeComplete.A118478Certificate.Block51Chunk0916
import PrimeComplete.A118478Certificate.Block51Chunk0917
import PrimeComplete.A118478Certificate.Block51Chunk0918
import PrimeComplete.A118478Certificate.Block51Chunk0919

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0114 : IndexChecks block51Primes (2^183) block51Pre block51Post 1824 1840 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1824 (1824+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0912
  · exact block51_chunk0913
  · exact block51_chunk0914
  · exact block51_chunk0915
  · exact block51_chunk0916
  · exact block51_chunk0917
  · exact block51_chunk0918
  · exact block51_chunk0919

end PrimeComplete.A118478Certificate.ThresholdTree
