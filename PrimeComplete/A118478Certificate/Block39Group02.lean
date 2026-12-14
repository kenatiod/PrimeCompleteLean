import PrimeComplete.A118478Certificate.Block39Chunk016
import PrimeComplete.A118478Certificate.Block39Chunk017
import PrimeComplete.A118478Certificate.Block39Chunk018
import PrimeComplete.A118478Certificate.Block39Chunk019
import PrimeComplete.A118478Certificate.Block39Chunk020
import PrimeComplete.A118478Certificate.Block39Chunk021
import PrimeComplete.A118478Certificate.Block39Chunk022
import PrimeComplete.A118478Certificate.Block39Chunk023

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block39_group02 : IndexChecks block39Primes (2^142) block39Pre block39Post 64 96 := by
  change IndexChecks block39Primes (2^142) block39Pre block39Post 64 (64+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block39_chunk016
  · exact block39_chunk017
  · exact block39_chunk018
  · exact block39_chunk019
  · exact block39_chunk020
  · exact block39_chunk021
  · exact block39_chunk022
  · exact block39_chunk023

end PrimeComplete.A118478Certificate.ThresholdTree
