import PrimeComplete.A118478Certificate.Block45Chunk056
import PrimeComplete.A118478Certificate.Block45Chunk057
import PrimeComplete.A118478Certificate.Block45Chunk058
import PrimeComplete.A118478Certificate.Block45Chunk059
import PrimeComplete.A118478Certificate.Block45Chunk060
import PrimeComplete.A118478Certificate.Block45Chunk061
import PrimeComplete.A118478Certificate.Block45Chunk062
import PrimeComplete.A118478Certificate.Block45Chunk063

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group07 : IndexChecks block45Primes (2^162) block45Pre block45Post 224 256 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 224 (224+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk056
  · exact block45_chunk057
  · exact block45_chunk058
  · exact block45_chunk059
  · exact block45_chunk060
  · exact block45_chunk061
  · exact block45_chunk062
  · exact block45_chunk063

end PrimeComplete.A118478Certificate.ThresholdTree
