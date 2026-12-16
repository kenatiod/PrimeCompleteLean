import PrimeComplete.A118478Certificate.Block51Chunk4048
import PrimeComplete.A118478Certificate.Block51Chunk4049
import PrimeComplete.A118478Certificate.Block51Chunk4050
import PrimeComplete.A118478Certificate.Block51Chunk4051
import PrimeComplete.A118478Certificate.Block51Chunk4052
import PrimeComplete.A118478Certificate.Block51Chunk4053
import PrimeComplete.A118478Certificate.Block51Chunk4054
import PrimeComplete.A118478Certificate.Block51Chunk4055

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0506 : IndexChecks block51Primes (2^183) block51Pre block51Post 8096 8112 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 8096 (8096+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk4048
  · exact block51_chunk4049
  · exact block51_chunk4050
  · exact block51_chunk4051
  · exact block51_chunk4052
  · exact block51_chunk4053
  · exact block51_chunk4054
  · exact block51_chunk4055

end PrimeComplete.A118478Certificate.ThresholdTree
