import PrimeComplete.A118478Certificate.Block51Chunk3944
import PrimeComplete.A118478Certificate.Block51Chunk3945
import PrimeComplete.A118478Certificate.Block51Chunk3946
import PrimeComplete.A118478Certificate.Block51Chunk3947
import PrimeComplete.A118478Certificate.Block51Chunk3948
import PrimeComplete.A118478Certificate.Block51Chunk3949
import PrimeComplete.A118478Certificate.Block51Chunk3950
import PrimeComplete.A118478Certificate.Block51Chunk3951

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0493 : IndexChecks block51Primes (2^183) block51Pre block51Post 7888 7904 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7888 (7888+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3944
  · exact block51_chunk3945
  · exact block51_chunk3946
  · exact block51_chunk3947
  · exact block51_chunk3948
  · exact block51_chunk3949
  · exact block51_chunk3950
  · exact block51_chunk3951

end PrimeComplete.A118478Certificate.ThresholdTree
