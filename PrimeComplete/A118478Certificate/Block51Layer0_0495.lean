import PrimeComplete.A118478Certificate.Block51Chunk3960
import PrimeComplete.A118478Certificate.Block51Chunk3961
import PrimeComplete.A118478Certificate.Block51Chunk3962
import PrimeComplete.A118478Certificate.Block51Chunk3963
import PrimeComplete.A118478Certificate.Block51Chunk3964
import PrimeComplete.A118478Certificate.Block51Chunk3965
import PrimeComplete.A118478Certificate.Block51Chunk3966
import PrimeComplete.A118478Certificate.Block51Chunk3967

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0495 : IndexChecks block51Primes (2^183) block51Pre block51Post 7920 7936 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7920 (7920+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3960
  · exact block51_chunk3961
  · exact block51_chunk3962
  · exact block51_chunk3963
  · exact block51_chunk3964
  · exact block51_chunk3965
  · exact block51_chunk3966
  · exact block51_chunk3967

end PrimeComplete.A118478Certificate.ThresholdTree
