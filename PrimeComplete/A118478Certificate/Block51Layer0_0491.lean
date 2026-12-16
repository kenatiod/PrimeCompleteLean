import PrimeComplete.A118478Certificate.Block51Chunk3928
import PrimeComplete.A118478Certificate.Block51Chunk3929
import PrimeComplete.A118478Certificate.Block51Chunk3930
import PrimeComplete.A118478Certificate.Block51Chunk3931
import PrimeComplete.A118478Certificate.Block51Chunk3932
import PrimeComplete.A118478Certificate.Block51Chunk3933
import PrimeComplete.A118478Certificate.Block51Chunk3934
import PrimeComplete.A118478Certificate.Block51Chunk3935

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0491 : IndexChecks block51Primes (2^183) block51Pre block51Post 7856 7872 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7856 (7856+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3928
  · exact block51_chunk3929
  · exact block51_chunk3930
  · exact block51_chunk3931
  · exact block51_chunk3932
  · exact block51_chunk3933
  · exact block51_chunk3934
  · exact block51_chunk3935

end PrimeComplete.A118478Certificate.ThresholdTree
