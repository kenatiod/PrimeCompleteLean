import PrimeComplete.A118478Certificate.Block51Chunk3904
import PrimeComplete.A118478Certificate.Block51Chunk3905
import PrimeComplete.A118478Certificate.Block51Chunk3906
import PrimeComplete.A118478Certificate.Block51Chunk3907
import PrimeComplete.A118478Certificate.Block51Chunk3908
import PrimeComplete.A118478Certificate.Block51Chunk3909
import PrimeComplete.A118478Certificate.Block51Chunk3910
import PrimeComplete.A118478Certificate.Block51Chunk3911

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0488 : IndexChecks block51Primes (2^183) block51Pre block51Post 7808 7824 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7808 (7808+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3904
  · exact block51_chunk3905
  · exact block51_chunk3906
  · exact block51_chunk3907
  · exact block51_chunk3908
  · exact block51_chunk3909
  · exact block51_chunk3910
  · exact block51_chunk3911

end PrimeComplete.A118478Certificate.ThresholdTree
