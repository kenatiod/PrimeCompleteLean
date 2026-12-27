import PrimeComplete.A118478Certificate.Block51Chunk0968
import PrimeComplete.A118478Certificate.Block51Chunk0969
import PrimeComplete.A118478Certificate.Block51Chunk0970
import PrimeComplete.A118478Certificate.Block51Chunk0971
import PrimeComplete.A118478Certificate.Block51Chunk0972
import PrimeComplete.A118478Certificate.Block51Chunk0973
import PrimeComplete.A118478Certificate.Block51Chunk0974
import PrimeComplete.A118478Certificate.Block51Chunk0975

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0121 : IndexChecks block51Primes (2^183) block51Pre block51Post 1936 1952 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1936 (1936+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0968
  · exact block51_chunk0969
  · exact block51_chunk0970
  · exact block51_chunk0971
  · exact block51_chunk0972
  · exact block51_chunk0973
  · exact block51_chunk0974
  · exact block51_chunk0975

end PrimeComplete.A118478Certificate.ThresholdTree
