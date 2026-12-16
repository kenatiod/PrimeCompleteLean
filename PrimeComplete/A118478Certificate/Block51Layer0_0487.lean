import PrimeComplete.A118478Certificate.Block51Chunk3896
import PrimeComplete.A118478Certificate.Block51Chunk3897
import PrimeComplete.A118478Certificate.Block51Chunk3898
import PrimeComplete.A118478Certificate.Block51Chunk3899
import PrimeComplete.A118478Certificate.Block51Chunk3900
import PrimeComplete.A118478Certificate.Block51Chunk3901
import PrimeComplete.A118478Certificate.Block51Chunk3902
import PrimeComplete.A118478Certificate.Block51Chunk3903

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0487 : IndexChecks block51Primes (2^183) block51Pre block51Post 7792 7808 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7792 (7792+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3896
  · exact block51_chunk3897
  · exact block51_chunk3898
  · exact block51_chunk3899
  · exact block51_chunk3900
  · exact block51_chunk3901
  · exact block51_chunk3902
  · exact block51_chunk3903

end PrimeComplete.A118478Certificate.ThresholdTree
