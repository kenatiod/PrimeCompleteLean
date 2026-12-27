import PrimeComplete.A118478Certificate.Block51Chunk1024
import PrimeComplete.A118478Certificate.Block51Chunk1025
import PrimeComplete.A118478Certificate.Block51Chunk1026
import PrimeComplete.A118478Certificate.Block51Chunk1027
import PrimeComplete.A118478Certificate.Block51Chunk1028
import PrimeComplete.A118478Certificate.Block51Chunk1029
import PrimeComplete.A118478Certificate.Block51Chunk1030
import PrimeComplete.A118478Certificate.Block51Chunk1031

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0128 : IndexChecks block51Primes (2^183) block51Pre block51Post 2048 2064 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2048 (2048+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1024
  · exact block51_chunk1025
  · exact block51_chunk1026
  · exact block51_chunk1027
  · exact block51_chunk1028
  · exact block51_chunk1029
  · exact block51_chunk1030
  · exact block51_chunk1031

end PrimeComplete.A118478Certificate.ThresholdTree
