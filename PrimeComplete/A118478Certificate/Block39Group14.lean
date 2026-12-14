import PrimeComplete.A118478Certificate.Block39Chunk112
import PrimeComplete.A118478Certificate.Block39Chunk113
import PrimeComplete.A118478Certificate.Block39Chunk114
import PrimeComplete.A118478Certificate.Block39Chunk115
import PrimeComplete.A118478Certificate.Block39Chunk116
import PrimeComplete.A118478Certificate.Block39Chunk117
import PrimeComplete.A118478Certificate.Block39Chunk118
import PrimeComplete.A118478Certificate.Block39Chunk119

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block39_group14 : IndexChecks block39Primes (2^142) block39Pre block39Post 448 480 := by
  change IndexChecks block39Primes (2^142) block39Pre block39Post 448 (448+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block39_chunk112
  · exact block39_chunk113
  · exact block39_chunk114
  · exact block39_chunk115
  · exact block39_chunk116
  · exact block39_chunk117
  · exact block39_chunk118
  · exact block39_chunk119

end PrimeComplete.A118478Certificate.ThresholdTree
