import PrimeComplete.A118478Certificate.Block45Chunk032
import PrimeComplete.A118478Certificate.Block45Chunk033
import PrimeComplete.A118478Certificate.Block45Chunk034
import PrimeComplete.A118478Certificate.Block45Chunk035
import PrimeComplete.A118478Certificate.Block45Chunk036
import PrimeComplete.A118478Certificate.Block45Chunk037
import PrimeComplete.A118478Certificate.Block45Chunk038
import PrimeComplete.A118478Certificate.Block45Chunk039

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group04 : IndexChecks block45Primes (2^162) block45Pre block45Post 128 160 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 128 (128+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk032
  · exact block45_chunk033
  · exact block45_chunk034
  · exact block45_chunk035
  · exact block45_chunk036
  · exact block45_chunk037
  · exact block45_chunk038
  · exact block45_chunk039

end PrimeComplete.A118478Certificate.ThresholdTree
