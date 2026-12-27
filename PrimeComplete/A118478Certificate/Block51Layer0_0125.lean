import PrimeComplete.A118478Certificate.Block51Chunk1000
import PrimeComplete.A118478Certificate.Block51Chunk1001
import PrimeComplete.A118478Certificate.Block51Chunk1002
import PrimeComplete.A118478Certificate.Block51Chunk1003
import PrimeComplete.A118478Certificate.Block51Chunk1004
import PrimeComplete.A118478Certificate.Block51Chunk1005
import PrimeComplete.A118478Certificate.Block51Chunk1006
import PrimeComplete.A118478Certificate.Block51Chunk1007

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0125 : IndexChecks block51Primes (2^183) block51Pre block51Post 2000 2016 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2000 (2000+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1000
  · exact block51_chunk1001
  · exact block51_chunk1002
  · exact block51_chunk1003
  · exact block51_chunk1004
  · exact block51_chunk1005
  · exact block51_chunk1006
  · exact block51_chunk1007

end PrimeComplete.A118478Certificate.ThresholdTree
