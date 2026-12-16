import PrimeComplete.A118478Certificate.Block51Chunk3776
import PrimeComplete.A118478Certificate.Block51Chunk3777
import PrimeComplete.A118478Certificate.Block51Chunk3778
import PrimeComplete.A118478Certificate.Block51Chunk3779
import PrimeComplete.A118478Certificate.Block51Chunk3780
import PrimeComplete.A118478Certificate.Block51Chunk3781
import PrimeComplete.A118478Certificate.Block51Chunk3782
import PrimeComplete.A118478Certificate.Block51Chunk3783

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0472 : IndexChecks block51Primes (2^183) block51Pre block51Post 7552 7568 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7552 (7552+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3776
  · exact block51_chunk3777
  · exact block51_chunk3778
  · exact block51_chunk3779
  · exact block51_chunk3780
  · exact block51_chunk3781
  · exact block51_chunk3782
  · exact block51_chunk3783

end PrimeComplete.A118478Certificate.ThresholdTree
