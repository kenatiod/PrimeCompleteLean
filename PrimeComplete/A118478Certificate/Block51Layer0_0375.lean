import PrimeComplete.A118478Certificate.Block51Chunk3000
import PrimeComplete.A118478Certificate.Block51Chunk3001
import PrimeComplete.A118478Certificate.Block51Chunk3002
import PrimeComplete.A118478Certificate.Block51Chunk3003
import PrimeComplete.A118478Certificate.Block51Chunk3004
import PrimeComplete.A118478Certificate.Block51Chunk3005
import PrimeComplete.A118478Certificate.Block51Chunk3006
import PrimeComplete.A118478Certificate.Block51Chunk3007

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0375 : IndexChecks block51Primes (2^183) block51Pre block51Post 6000 6016 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6000 (6000+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3000
  · exact block51_chunk3001
  · exact block51_chunk3002
  · exact block51_chunk3003
  · exact block51_chunk3004
  · exact block51_chunk3005
  · exact block51_chunk3006
  · exact block51_chunk3007

end PrimeComplete.A118478Certificate.ThresholdTree
