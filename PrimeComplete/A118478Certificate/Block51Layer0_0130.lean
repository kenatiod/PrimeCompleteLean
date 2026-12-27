import PrimeComplete.A118478Certificate.Block51Chunk1040
import PrimeComplete.A118478Certificate.Block51Chunk1041
import PrimeComplete.A118478Certificate.Block51Chunk1042
import PrimeComplete.A118478Certificate.Block51Chunk1043
import PrimeComplete.A118478Certificate.Block51Chunk1044
import PrimeComplete.A118478Certificate.Block51Chunk1045
import PrimeComplete.A118478Certificate.Block51Chunk1046
import PrimeComplete.A118478Certificate.Block51Chunk1047

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0130 : IndexChecks block51Primes (2^183) block51Pre block51Post 2080 2096 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2080 (2080+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1040
  · exact block51_chunk1041
  · exact block51_chunk1042
  · exact block51_chunk1043
  · exact block51_chunk1044
  · exact block51_chunk1045
  · exact block51_chunk1046
  · exact block51_chunk1047

end PrimeComplete.A118478Certificate.ThresholdTree
