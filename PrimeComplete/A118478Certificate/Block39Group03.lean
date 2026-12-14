import PrimeComplete.A118478Certificate.Block39Chunk024
import PrimeComplete.A118478Certificate.Block39Chunk025
import PrimeComplete.A118478Certificate.Block39Chunk026
import PrimeComplete.A118478Certificate.Block39Chunk027
import PrimeComplete.A118478Certificate.Block39Chunk028
import PrimeComplete.A118478Certificate.Block39Chunk029
import PrimeComplete.A118478Certificate.Block39Chunk030
import PrimeComplete.A118478Certificate.Block39Chunk031

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block39_group03 : IndexChecks block39Primes (2^142) block39Pre block39Post 96 128 := by
  change IndexChecks block39Primes (2^142) block39Pre block39Post 96 (96+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block39_chunk024
  · exact block39_chunk025
  · exact block39_chunk026
  · exact block39_chunk027
  · exact block39_chunk028
  · exact block39_chunk029
  · exact block39_chunk030
  · exact block39_chunk031

end PrimeComplete.A118478Certificate.ThresholdTree
