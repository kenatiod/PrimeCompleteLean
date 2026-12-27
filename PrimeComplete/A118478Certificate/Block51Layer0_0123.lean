import PrimeComplete.A118478Certificate.Block51Chunk0984
import PrimeComplete.A118478Certificate.Block51Chunk0985
import PrimeComplete.A118478Certificate.Block51Chunk0986
import PrimeComplete.A118478Certificate.Block51Chunk0987
import PrimeComplete.A118478Certificate.Block51Chunk0988
import PrimeComplete.A118478Certificate.Block51Chunk0989
import PrimeComplete.A118478Certificate.Block51Chunk0990
import PrimeComplete.A118478Certificate.Block51Chunk0991

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0123 : IndexChecks block51Primes (2^183) block51Pre block51Post 1968 1984 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1968 (1968+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0984
  · exact block51_chunk0985
  · exact block51_chunk0986
  · exact block51_chunk0987
  · exact block51_chunk0988
  · exact block51_chunk0989
  · exact block51_chunk0990
  · exact block51_chunk0991

end PrimeComplete.A118478Certificate.ThresholdTree
