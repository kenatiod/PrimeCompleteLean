import PrimeComplete.A118478Certificate.Block45Chunk112
import PrimeComplete.A118478Certificate.Block45Chunk113
import PrimeComplete.A118478Certificate.Block45Chunk114
import PrimeComplete.A118478Certificate.Block45Chunk115
import PrimeComplete.A118478Certificate.Block45Chunk116
import PrimeComplete.A118478Certificate.Block45Chunk117
import PrimeComplete.A118478Certificate.Block45Chunk118
import PrimeComplete.A118478Certificate.Block45Chunk119

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group14 : IndexChecks block45Primes (2^162) block45Pre block45Post 448 480 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 448 (448+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk112
  · exact block45_chunk113
  · exact block45_chunk114
  · exact block45_chunk115
  · exact block45_chunk116
  · exact block45_chunk117
  · exact block45_chunk118
  · exact block45_chunk119

end PrimeComplete.A118478Certificate.ThresholdTree
