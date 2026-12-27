import PrimeComplete.A118478Certificate.Block51Chunk0976
import PrimeComplete.A118478Certificate.Block51Chunk0977
import PrimeComplete.A118478Certificate.Block51Chunk0978
import PrimeComplete.A118478Certificate.Block51Chunk0979
import PrimeComplete.A118478Certificate.Block51Chunk0980
import PrimeComplete.A118478Certificate.Block51Chunk0981
import PrimeComplete.A118478Certificate.Block51Chunk0982
import PrimeComplete.A118478Certificate.Block51Chunk0983

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0122 : IndexChecks block51Primes (2^183) block51Pre block51Post 1952 1968 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1952 (1952+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0976
  · exact block51_chunk0977
  · exact block51_chunk0978
  · exact block51_chunk0979
  · exact block51_chunk0980
  · exact block51_chunk0981
  · exact block51_chunk0982
  · exact block51_chunk0983

end PrimeComplete.A118478Certificate.ThresholdTree
