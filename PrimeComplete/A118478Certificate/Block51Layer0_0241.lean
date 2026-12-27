import PrimeComplete.A118478Certificate.Block51Chunk1928
import PrimeComplete.A118478Certificate.Block51Chunk1929
import PrimeComplete.A118478Certificate.Block51Chunk1930
import PrimeComplete.A118478Certificate.Block51Chunk1931
import PrimeComplete.A118478Certificate.Block51Chunk1932
import PrimeComplete.A118478Certificate.Block51Chunk1933
import PrimeComplete.A118478Certificate.Block51Chunk1934
import PrimeComplete.A118478Certificate.Block51Chunk1935

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0241 : IndexChecks block51Primes (2^183) block51Pre block51Post 3856 3872 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3856 (3856+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1928
  · exact block51_chunk1929
  · exact block51_chunk1930
  · exact block51_chunk1931
  · exact block51_chunk1932
  · exact block51_chunk1933
  · exact block51_chunk1934
  · exact block51_chunk1935

end PrimeComplete.A118478Certificate.ThresholdTree
