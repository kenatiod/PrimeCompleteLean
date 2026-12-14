import PrimeComplete.A118478Certificate.Block45Chunk016
import PrimeComplete.A118478Certificate.Block45Chunk017
import PrimeComplete.A118478Certificate.Block45Chunk018
import PrimeComplete.A118478Certificate.Block45Chunk019
import PrimeComplete.A118478Certificate.Block45Chunk020
import PrimeComplete.A118478Certificate.Block45Chunk021
import PrimeComplete.A118478Certificate.Block45Chunk022
import PrimeComplete.A118478Certificate.Block45Chunk023

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group02 : IndexChecks block45Primes (2^162) block45Pre block45Post 64 96 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 64 (64+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk016
  · exact block45_chunk017
  · exact block45_chunk018
  · exact block45_chunk019
  · exact block45_chunk020
  · exact block45_chunk021
  · exact block45_chunk022
  · exact block45_chunk023

end PrimeComplete.A118478Certificate.ThresholdTree
