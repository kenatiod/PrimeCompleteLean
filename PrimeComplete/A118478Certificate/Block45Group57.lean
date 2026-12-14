import PrimeComplete.A118478Certificate.Block45Chunk456
import PrimeComplete.A118478Certificate.Block45Chunk457
import PrimeComplete.A118478Certificate.Block45Chunk458
import PrimeComplete.A118478Certificate.Block45Chunk459
import PrimeComplete.A118478Certificate.Block45Chunk460
import PrimeComplete.A118478Certificate.Block45Chunk461
import PrimeComplete.A118478Certificate.Block45Chunk462
import PrimeComplete.A118478Certificate.Block45Chunk463

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group57 : IndexChecks block45Primes (2^162) block45Pre block45Post 1824 1856 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 1824 (1824+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk456
  · exact block45_chunk457
  · exact block45_chunk458
  · exact block45_chunk459
  · exact block45_chunk460
  · exact block45_chunk461
  · exact block45_chunk462
  · exact block45_chunk463

end PrimeComplete.A118478Certificate.ThresholdTree
