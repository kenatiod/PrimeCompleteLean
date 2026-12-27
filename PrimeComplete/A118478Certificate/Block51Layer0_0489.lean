import PrimeComplete.A118478Certificate.Block51Chunk3912
import PrimeComplete.A118478Certificate.Block51Chunk3913
import PrimeComplete.A118478Certificate.Block51Chunk3914
import PrimeComplete.A118478Certificate.Block51Chunk3915
import PrimeComplete.A118478Certificate.Block51Chunk3916
import PrimeComplete.A118478Certificate.Block51Chunk3917
import PrimeComplete.A118478Certificate.Block51Chunk3918
import PrimeComplete.A118478Certificate.Block51Chunk3919

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0489 : IndexChecks block51Primes (2^183) block51Pre block51Post 7824 7840 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7824 (7824+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3912
  · exact block51_chunk3913
  · exact block51_chunk3914
  · exact block51_chunk3915
  · exact block51_chunk3916
  · exact block51_chunk3917
  · exact block51_chunk3918
  · exact block51_chunk3919

end PrimeComplete.A118478Certificate.ThresholdTree
