import PrimeComplete.A118478Certificate.Block39Chunk080
import PrimeComplete.A118478Certificate.Block39Chunk081
import PrimeComplete.A118478Certificate.Block39Chunk082
import PrimeComplete.A118478Certificate.Block39Chunk083
import PrimeComplete.A118478Certificate.Block39Chunk084
import PrimeComplete.A118478Certificate.Block39Chunk085
import PrimeComplete.A118478Certificate.Block39Chunk086
import PrimeComplete.A118478Certificate.Block39Chunk087

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block39_group10 : IndexChecks block39Primes (2^142) block39Pre block39Post 320 352 := by
  change IndexChecks block39Primes (2^142) block39Pre block39Post 320 (320+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block39_chunk080
  · exact block39_chunk081
  · exact block39_chunk082
  · exact block39_chunk083
  · exact block39_chunk084
  · exact block39_chunk085
  · exact block39_chunk086
  · exact block39_chunk087

end PrimeComplete.A118478Certificate.ThresholdTree
