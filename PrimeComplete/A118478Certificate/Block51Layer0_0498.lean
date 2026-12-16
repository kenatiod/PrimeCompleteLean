import PrimeComplete.A118478Certificate.Block51Chunk3984
import PrimeComplete.A118478Certificate.Block51Chunk3985
import PrimeComplete.A118478Certificate.Block51Chunk3986
import PrimeComplete.A118478Certificate.Block51Chunk3987
import PrimeComplete.A118478Certificate.Block51Chunk3988
import PrimeComplete.A118478Certificate.Block51Chunk3989
import PrimeComplete.A118478Certificate.Block51Chunk3990
import PrimeComplete.A118478Certificate.Block51Chunk3991

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0498 : IndexChecks block51Primes (2^183) block51Pre block51Post 7968 7984 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7968 (7968+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3984
  · exact block51_chunk3985
  · exact block51_chunk3986
  · exact block51_chunk3987
  · exact block51_chunk3988
  · exact block51_chunk3989
  · exact block51_chunk3990
  · exact block51_chunk3991

end PrimeComplete.A118478Certificate.ThresholdTree
