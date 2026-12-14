import PrimeComplete.A118478Certificate.Block39Chunk120
import PrimeComplete.A118478Certificate.Block39Chunk121
import PrimeComplete.A118478Certificate.Block39Chunk122
import PrimeComplete.A118478Certificate.Block39Chunk123
import PrimeComplete.A118478Certificate.Block39Chunk124
import PrimeComplete.A118478Certificate.Block39Chunk125
import PrimeComplete.A118478Certificate.Block39Chunk126
import PrimeComplete.A118478Certificate.Block39Chunk127

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block39_group15 : IndexChecks block39Primes (2^142) block39Pre block39Post 480 512 := by
  change IndexChecks block39Primes (2^142) block39Pre block39Post 480 (480+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block39_chunk120
  · exact block39_chunk121
  · exact block39_chunk122
  · exact block39_chunk123
  · exact block39_chunk124
  · exact block39_chunk125
  · exact block39_chunk126
  · exact block39_chunk127

end PrimeComplete.A118478Certificate.ThresholdTree
