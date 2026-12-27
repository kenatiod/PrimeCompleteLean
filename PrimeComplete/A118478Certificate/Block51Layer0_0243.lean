import PrimeComplete.A118478Certificate.Block51Chunk1944
import PrimeComplete.A118478Certificate.Block51Chunk1945
import PrimeComplete.A118478Certificate.Block51Chunk1946
import PrimeComplete.A118478Certificate.Block51Chunk1947
import PrimeComplete.A118478Certificate.Block51Chunk1948
import PrimeComplete.A118478Certificate.Block51Chunk1949
import PrimeComplete.A118478Certificate.Block51Chunk1950
import PrimeComplete.A118478Certificate.Block51Chunk1951

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0243 : IndexChecks block51Primes (2^183) block51Pre block51Post 3888 3904 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3888 (3888+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1944
  · exact block51_chunk1945
  · exact block51_chunk1946
  · exact block51_chunk1947
  · exact block51_chunk1948
  · exact block51_chunk1949
  · exact block51_chunk1950
  · exact block51_chunk1951

end PrimeComplete.A118478Certificate.ThresholdTree
