import PrimeComplete.A118478Certificate.Block45Chunk472
import PrimeComplete.A118478Certificate.Block45Chunk473
import PrimeComplete.A118478Certificate.Block45Chunk474
import PrimeComplete.A118478Certificate.Block45Chunk475
import PrimeComplete.A118478Certificate.Block45Chunk476
import PrimeComplete.A118478Certificate.Block45Chunk477
import PrimeComplete.A118478Certificate.Block45Chunk478
import PrimeComplete.A118478Certificate.Block45Chunk479

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group59 : IndexChecks block45Primes (2^162) block45Pre block45Post 1888 1920 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 1888 (1888+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk472
  · exact block45_chunk473
  · exact block45_chunk474
  · exact block45_chunk475
  · exact block45_chunk476
  · exact block45_chunk477
  · exact block45_chunk478
  · exact block45_chunk479

end PrimeComplete.A118478Certificate.ThresholdTree
