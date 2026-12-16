import PrimeComplete.A118478Certificate.Block51Chunk1976
import PrimeComplete.A118478Certificate.Block51Chunk1977
import PrimeComplete.A118478Certificate.Block51Chunk1978
import PrimeComplete.A118478Certificate.Block51Chunk1979
import PrimeComplete.A118478Certificate.Block51Chunk1980
import PrimeComplete.A118478Certificate.Block51Chunk1981
import PrimeComplete.A118478Certificate.Block51Chunk1982
import PrimeComplete.A118478Certificate.Block51Chunk1983

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0247 : IndexChecks block51Primes (2^183) block51Pre block51Post 3952 3968 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3952 (3952+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1976
  · exact block51_chunk1977
  · exact block51_chunk1978
  · exact block51_chunk1979
  · exact block51_chunk1980
  · exact block51_chunk1981
  · exact block51_chunk1982
  · exact block51_chunk1983

end PrimeComplete.A118478Certificate.ThresholdTree
