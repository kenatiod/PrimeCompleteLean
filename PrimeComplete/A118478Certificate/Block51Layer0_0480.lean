import PrimeComplete.A118478Certificate.Block51Chunk3840
import PrimeComplete.A118478Certificate.Block51Chunk3841
import PrimeComplete.A118478Certificate.Block51Chunk3842
import PrimeComplete.A118478Certificate.Block51Chunk3843
import PrimeComplete.A118478Certificate.Block51Chunk3844
import PrimeComplete.A118478Certificate.Block51Chunk3845
import PrimeComplete.A118478Certificate.Block51Chunk3846
import PrimeComplete.A118478Certificate.Block51Chunk3847

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0480 : IndexChecks block51Primes (2^183) block51Pre block51Post 7680 7696 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7680 (7680+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3840
  · exact block51_chunk3841
  · exact block51_chunk3842
  · exact block51_chunk3843
  · exact block51_chunk3844
  · exact block51_chunk3845
  · exact block51_chunk3846
  · exact block51_chunk3847

end PrimeComplete.A118478Certificate.ThresholdTree
