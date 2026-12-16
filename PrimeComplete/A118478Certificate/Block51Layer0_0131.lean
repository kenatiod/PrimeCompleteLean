import PrimeComplete.A118478Certificate.Block51Chunk1048
import PrimeComplete.A118478Certificate.Block51Chunk1049
import PrimeComplete.A118478Certificate.Block51Chunk1050
import PrimeComplete.A118478Certificate.Block51Chunk1051
import PrimeComplete.A118478Certificate.Block51Chunk1052
import PrimeComplete.A118478Certificate.Block51Chunk1053
import PrimeComplete.A118478Certificate.Block51Chunk1054
import PrimeComplete.A118478Certificate.Block51Chunk1055

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0131 : IndexChecks block51Primes (2^183) block51Pre block51Post 2096 2112 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2096 (2096+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1048
  · exact block51_chunk1049
  · exact block51_chunk1050
  · exact block51_chunk1051
  · exact block51_chunk1052
  · exact block51_chunk1053
  · exact block51_chunk1054
  · exact block51_chunk1055

end PrimeComplete.A118478Certificate.ThresholdTree
