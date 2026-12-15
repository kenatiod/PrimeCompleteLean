import PrimeComplete.A118478Certificate.Block45Chunk496
import PrimeComplete.A118478Certificate.Block45Chunk497
import PrimeComplete.A118478Certificate.Block45Chunk498
import PrimeComplete.A118478Certificate.Block45Chunk499
import PrimeComplete.A118478Certificate.Block45Chunk500
import PrimeComplete.A118478Certificate.Block45Chunk501
import PrimeComplete.A118478Certificate.Block45Chunk502
import PrimeComplete.A118478Certificate.Block45Chunk503

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group62 : IndexChecks block45Primes (2^162) block45Pre block45Post 1984 2016 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 1984 (1984+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk496
  · exact block45_chunk497
  · exact block45_chunk498
  · exact block45_chunk499
  · exact block45_chunk500
  · exact block45_chunk501
  · exact block45_chunk502
  · exact block45_chunk503

end PrimeComplete.A118478Certificate.ThresholdTree
