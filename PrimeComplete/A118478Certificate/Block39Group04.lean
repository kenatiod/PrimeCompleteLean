import PrimeComplete.A118478Certificate.Block39Chunk032
import PrimeComplete.A118478Certificate.Block39Chunk033
import PrimeComplete.A118478Certificate.Block39Chunk034
import PrimeComplete.A118478Certificate.Block39Chunk035
import PrimeComplete.A118478Certificate.Block39Chunk036
import PrimeComplete.A118478Certificate.Block39Chunk037
import PrimeComplete.A118478Certificate.Block39Chunk038
import PrimeComplete.A118478Certificate.Block39Chunk039

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block39_group04 : IndexChecks block39Primes (2^142) block39Pre block39Post 128 160 := by
  change IndexChecks block39Primes (2^142) block39Pre block39Post 128 (128+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block39_chunk032
  · exact block39_chunk033
  · exact block39_chunk034
  · exact block39_chunk035
  · exact block39_chunk036
  · exact block39_chunk037
  · exact block39_chunk038
  · exact block39_chunk039

end PrimeComplete.A118478Certificate.ThresholdTree
