import PrimeComplete.A118478Certificate.Block51Chunk3936
import PrimeComplete.A118478Certificate.Block51Chunk3937
import PrimeComplete.A118478Certificate.Block51Chunk3938
import PrimeComplete.A118478Certificate.Block51Chunk3939
import PrimeComplete.A118478Certificate.Block51Chunk3940
import PrimeComplete.A118478Certificate.Block51Chunk3941
import PrimeComplete.A118478Certificate.Block51Chunk3942
import PrimeComplete.A118478Certificate.Block51Chunk3943

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0492 : IndexChecks block51Primes (2^183) block51Pre block51Post 7872 7888 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7872 (7872+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3936
  · exact block51_chunk3937
  · exact block51_chunk3938
  · exact block51_chunk3939
  · exact block51_chunk3940
  · exact block51_chunk3941
  · exact block51_chunk3942
  · exact block51_chunk3943

end PrimeComplete.A118478Certificate.ThresholdTree
