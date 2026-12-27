import PrimeComplete.A118478Certificate.Block51Chunk3720
import PrimeComplete.A118478Certificate.Block51Chunk3721
import PrimeComplete.A118478Certificate.Block51Chunk3722
import PrimeComplete.A118478Certificate.Block51Chunk3723
import PrimeComplete.A118478Certificate.Block51Chunk3724
import PrimeComplete.A118478Certificate.Block51Chunk3725
import PrimeComplete.A118478Certificate.Block51Chunk3726
import PrimeComplete.A118478Certificate.Block51Chunk3727

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0465 : IndexChecks block51Primes (2^183) block51Pre block51Post 7440 7456 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7440 (7440+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3720
  · exact block51_chunk3721
  · exact block51_chunk3722
  · exact block51_chunk3723
  · exact block51_chunk3724
  · exact block51_chunk3725
  · exact block51_chunk3726
  · exact block51_chunk3727

end PrimeComplete.A118478Certificate.ThresholdTree
