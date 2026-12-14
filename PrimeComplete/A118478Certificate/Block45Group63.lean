import PrimeComplete.A118478Certificate.Block45Chunk504
import PrimeComplete.A118478Certificate.Block45Chunk505
import PrimeComplete.A118478Certificate.Block45Chunk506
import PrimeComplete.A118478Certificate.Block45Chunk507
import PrimeComplete.A118478Certificate.Block45Chunk508
import PrimeComplete.A118478Certificate.Block45Chunk509
import PrimeComplete.A118478Certificate.Block45Chunk510
import PrimeComplete.A118478Certificate.Block45Chunk511

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group63 : IndexChecks block45Primes (2^162) block45Pre block45Post 2016 2048 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 2016 (2016+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk504
  · exact block45_chunk505
  · exact block45_chunk506
  · exact block45_chunk507
  · exact block45_chunk508
  · exact block45_chunk509
  · exact block45_chunk510
  · exact block45_chunk511

end PrimeComplete.A118478Certificate.ThresholdTree
