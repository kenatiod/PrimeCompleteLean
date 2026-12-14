import PrimeComplete.A118478Certificate.Block39Chunk008
import PrimeComplete.A118478Certificate.Block39Chunk009
import PrimeComplete.A118478Certificate.Block39Chunk010
import PrimeComplete.A118478Certificate.Block39Chunk011
import PrimeComplete.A118478Certificate.Block39Chunk012
import PrimeComplete.A118478Certificate.Block39Chunk013
import PrimeComplete.A118478Certificate.Block39Chunk014
import PrimeComplete.A118478Certificate.Block39Chunk015

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block39_group01 : IndexChecks block39Primes (2^142) block39Pre block39Post 32 64 := by
  change IndexChecks block39Primes (2^142) block39Pre block39Post 32 (32+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block39_chunk008
  · exact block39_chunk009
  · exact block39_chunk010
  · exact block39_chunk011
  · exact block39_chunk012
  · exact block39_chunk013
  · exact block39_chunk014
  · exact block39_chunk015

end PrimeComplete.A118478Certificate.ThresholdTree
