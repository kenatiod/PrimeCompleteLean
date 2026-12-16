import PrimeComplete.A118478Certificate.Block51Chunk1912
import PrimeComplete.A118478Certificate.Block51Chunk1913
import PrimeComplete.A118478Certificate.Block51Chunk1914
import PrimeComplete.A118478Certificate.Block51Chunk1915
import PrimeComplete.A118478Certificate.Block51Chunk1916
import PrimeComplete.A118478Certificate.Block51Chunk1917
import PrimeComplete.A118478Certificate.Block51Chunk1918
import PrimeComplete.A118478Certificate.Block51Chunk1919

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0239 : IndexChecks block51Primes (2^183) block51Pre block51Post 3824 3840 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3824 (3824+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1912
  · exact block51_chunk1913
  · exact block51_chunk1914
  · exact block51_chunk1915
  · exact block51_chunk1916
  · exact block51_chunk1917
  · exact block51_chunk1918
  · exact block51_chunk1919

end PrimeComplete.A118478Certificate.ThresholdTree
