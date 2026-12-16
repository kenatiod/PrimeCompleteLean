import PrimeComplete.A118478Certificate.Block51Chunk4088
import PrimeComplete.A118478Certificate.Block51Chunk4089
import PrimeComplete.A118478Certificate.Block51Chunk4090
import PrimeComplete.A118478Certificate.Block51Chunk4091
import PrimeComplete.A118478Certificate.Block51Chunk4092
import PrimeComplete.A118478Certificate.Block51Chunk4093
import PrimeComplete.A118478Certificate.Block51Chunk4094
import PrimeComplete.A118478Certificate.Block51Chunk4095

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0511 : IndexChecks block51Primes (2^183) block51Pre block51Post 8176 8192 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 8176 (8176+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk4088
  · exact block51_chunk4089
  · exact block51_chunk4090
  · exact block51_chunk4091
  · exact block51_chunk4092
  · exact block51_chunk4093
  · exact block51_chunk4094
  · exact block51_chunk4095

end PrimeComplete.A118478Certificate.ThresholdTree
