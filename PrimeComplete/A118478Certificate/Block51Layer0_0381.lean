import PrimeComplete.A118478Certificate.Block51Chunk3048
import PrimeComplete.A118478Certificate.Block51Chunk3049
import PrimeComplete.A118478Certificate.Block51Chunk3050
import PrimeComplete.A118478Certificate.Block51Chunk3051
import PrimeComplete.A118478Certificate.Block51Chunk3052
import PrimeComplete.A118478Certificate.Block51Chunk3053
import PrimeComplete.A118478Certificate.Block51Chunk3054
import PrimeComplete.A118478Certificate.Block51Chunk3055

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0381 : IndexChecks block51Primes (2^183) block51Pre block51Post 6096 6112 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6096 (6096+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3048
  · exact block51_chunk3049
  · exact block51_chunk3050
  · exact block51_chunk3051
  · exact block51_chunk3052
  · exact block51_chunk3053
  · exact block51_chunk3054
  · exact block51_chunk3055

end PrimeComplete.A118478Certificate.ThresholdTree
