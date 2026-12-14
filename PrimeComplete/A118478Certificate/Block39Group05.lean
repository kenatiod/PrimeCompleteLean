import PrimeComplete.A118478Certificate.Block39Chunk040
import PrimeComplete.A118478Certificate.Block39Chunk041
import PrimeComplete.A118478Certificate.Block39Chunk042
import PrimeComplete.A118478Certificate.Block39Chunk043
import PrimeComplete.A118478Certificate.Block39Chunk044
import PrimeComplete.A118478Certificate.Block39Chunk045
import PrimeComplete.A118478Certificate.Block39Chunk046
import PrimeComplete.A118478Certificate.Block39Chunk047

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block39_group05 : IndexChecks block39Primes (2^142) block39Pre block39Post 160 192 := by
  change IndexChecks block39Primes (2^142) block39Pre block39Post 160 (160+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block39_chunk040
  · exact block39_chunk041
  · exact block39_chunk042
  · exact block39_chunk043
  · exact block39_chunk044
  · exact block39_chunk045
  · exact block39_chunk046
  · exact block39_chunk047

end PrimeComplete.A118478Certificate.ThresholdTree
