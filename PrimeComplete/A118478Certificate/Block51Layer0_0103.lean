import PrimeComplete.A118478Certificate.Block51Chunk0824
import PrimeComplete.A118478Certificate.Block51Chunk0825
import PrimeComplete.A118478Certificate.Block51Chunk0826
import PrimeComplete.A118478Certificate.Block51Chunk0827
import PrimeComplete.A118478Certificate.Block51Chunk0828
import PrimeComplete.A118478Certificate.Block51Chunk0829
import PrimeComplete.A118478Certificate.Block51Chunk0830
import PrimeComplete.A118478Certificate.Block51Chunk0831

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0103 : IndexChecks block51Primes (2^183) block51Pre block51Post 1648 1664 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1648 (1648+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0824
  · exact block51_chunk0825
  · exact block51_chunk0826
  · exact block51_chunk0827
  · exact block51_chunk0828
  · exact block51_chunk0829
  · exact block51_chunk0830
  · exact block51_chunk0831

end PrimeComplete.A118478Certificate.ThresholdTree
