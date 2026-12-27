import PrimeComplete.A118478Certificate.Block51Chunk4032
import PrimeComplete.A118478Certificate.Block51Chunk4033
import PrimeComplete.A118478Certificate.Block51Chunk4034
import PrimeComplete.A118478Certificate.Block51Chunk4035
import PrimeComplete.A118478Certificate.Block51Chunk4036
import PrimeComplete.A118478Certificate.Block51Chunk4037
import PrimeComplete.A118478Certificate.Block51Chunk4038
import PrimeComplete.A118478Certificate.Block51Chunk4039

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0504 : IndexChecks block51Primes (2^183) block51Pre block51Post 8064 8080 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 8064 (8064+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk4032
  · exact block51_chunk4033
  · exact block51_chunk4034
  · exact block51_chunk4035
  · exact block51_chunk4036
  · exact block51_chunk4037
  · exact block51_chunk4038
  · exact block51_chunk4039

end PrimeComplete.A118478Certificate.ThresholdTree
