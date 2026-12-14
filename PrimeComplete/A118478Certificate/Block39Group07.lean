import PrimeComplete.A118478Certificate.Block39Chunk056
import PrimeComplete.A118478Certificate.Block39Chunk057
import PrimeComplete.A118478Certificate.Block39Chunk058
import PrimeComplete.A118478Certificate.Block39Chunk059
import PrimeComplete.A118478Certificate.Block39Chunk060
import PrimeComplete.A118478Certificate.Block39Chunk061
import PrimeComplete.A118478Certificate.Block39Chunk062
import PrimeComplete.A118478Certificate.Block39Chunk063

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block39_group07 : IndexChecks block39Primes (2^142) block39Pre block39Post 224 256 := by
  change IndexChecks block39Primes (2^142) block39Pre block39Post 224 (224+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block39_chunk056
  · exact block39_chunk057
  · exact block39_chunk058
  · exact block39_chunk059
  · exact block39_chunk060
  · exact block39_chunk061
  · exact block39_chunk062
  · exact block39_chunk063

end PrimeComplete.A118478Certificate.ThresholdTree
