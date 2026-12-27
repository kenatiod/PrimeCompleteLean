import PrimeComplete.A118478Certificate.Block51Chunk1936
import PrimeComplete.A118478Certificate.Block51Chunk1937
import PrimeComplete.A118478Certificate.Block51Chunk1938
import PrimeComplete.A118478Certificate.Block51Chunk1939
import PrimeComplete.A118478Certificate.Block51Chunk1940
import PrimeComplete.A118478Certificate.Block51Chunk1941
import PrimeComplete.A118478Certificate.Block51Chunk1942
import PrimeComplete.A118478Certificate.Block51Chunk1943

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0242 : IndexChecks block51Primes (2^183) block51Pre block51Post 3872 3888 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3872 (3872+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1936
  · exact block51_chunk1937
  · exact block51_chunk1938
  · exact block51_chunk1939
  · exact block51_chunk1940
  · exact block51_chunk1941
  · exact block51_chunk1942
  · exact block51_chunk1943

end PrimeComplete.A118478Certificate.ThresholdTree
