import PrimeComplete.A118478Certificate.Block39Chunk064
import PrimeComplete.A118478Certificate.Block39Chunk065
import PrimeComplete.A118478Certificate.Block39Chunk066
import PrimeComplete.A118478Certificate.Block39Chunk067
import PrimeComplete.A118478Certificate.Block39Chunk068
import PrimeComplete.A118478Certificate.Block39Chunk069
import PrimeComplete.A118478Certificate.Block39Chunk070
import PrimeComplete.A118478Certificate.Block39Chunk071

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block39_group08 : IndexChecks block39Primes (2^142) block39Pre block39Post 256 288 := by
  change IndexChecks block39Primes (2^142) block39Pre block39Post 256 (256+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block39_chunk064
  · exact block39_chunk065
  · exact block39_chunk066
  · exact block39_chunk067
  · exact block39_chunk068
  · exact block39_chunk069
  · exact block39_chunk070
  · exact block39_chunk071

end PrimeComplete.A118478Certificate.ThresholdTree
