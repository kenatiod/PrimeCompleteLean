import PrimeComplete.A118478Certificate.Block51Chunk4040
import PrimeComplete.A118478Certificate.Block51Chunk4041
import PrimeComplete.A118478Certificate.Block51Chunk4042
import PrimeComplete.A118478Certificate.Block51Chunk4043
import PrimeComplete.A118478Certificate.Block51Chunk4044
import PrimeComplete.A118478Certificate.Block51Chunk4045
import PrimeComplete.A118478Certificate.Block51Chunk4046
import PrimeComplete.A118478Certificate.Block51Chunk4047

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0505 : IndexChecks block51Primes (2^183) block51Pre block51Post 8080 8096 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 8080 (8080+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk4040
  · exact block51_chunk4041
  · exact block51_chunk4042
  · exact block51_chunk4043
  · exact block51_chunk4044
  · exact block51_chunk4045
  · exact block51_chunk4046
  · exact block51_chunk4047

end PrimeComplete.A118478Certificate.ThresholdTree
