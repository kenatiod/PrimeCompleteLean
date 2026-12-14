import PrimeComplete.A118478Certificate.Block45Chunk024
import PrimeComplete.A118478Certificate.Block45Chunk025
import PrimeComplete.A118478Certificate.Block45Chunk026
import PrimeComplete.A118478Certificate.Block45Chunk027
import PrimeComplete.A118478Certificate.Block45Chunk028
import PrimeComplete.A118478Certificate.Block45Chunk029
import PrimeComplete.A118478Certificate.Block45Chunk030
import PrimeComplete.A118478Certificate.Block45Chunk031

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group03 : IndexChecks block45Primes (2^162) block45Pre block45Post 96 128 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 96 (96+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk024
  · exact block45_chunk025
  · exact block45_chunk026
  · exact block45_chunk027
  · exact block45_chunk028
  · exact block45_chunk029
  · exact block45_chunk030
  · exact block45_chunk031

end PrimeComplete.A118478Certificate.ThresholdTree
