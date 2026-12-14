import PrimeComplete.A118478Certificate.Block45Chunk008
import PrimeComplete.A118478Certificate.Block45Chunk009
import PrimeComplete.A118478Certificate.Block45Chunk010
import PrimeComplete.A118478Certificate.Block45Chunk011
import PrimeComplete.A118478Certificate.Block45Chunk012
import PrimeComplete.A118478Certificate.Block45Chunk013
import PrimeComplete.A118478Certificate.Block45Chunk014
import PrimeComplete.A118478Certificate.Block45Chunk015

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group01 : IndexChecks block45Primes (2^162) block45Pre block45Post 32 64 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 32 (32+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk008
  · exact block45_chunk009
  · exact block45_chunk010
  · exact block45_chunk011
  · exact block45_chunk012
  · exact block45_chunk013
  · exact block45_chunk014
  · exact block45_chunk015

end PrimeComplete.A118478Certificate.ThresholdTree
