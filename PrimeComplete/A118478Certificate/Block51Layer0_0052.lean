import PrimeComplete.A118478Certificate.Block51Chunk0416
import PrimeComplete.A118478Certificate.Block51Chunk0417
import PrimeComplete.A118478Certificate.Block51Chunk0418
import PrimeComplete.A118478Certificate.Block51Chunk0419
import PrimeComplete.A118478Certificate.Block51Chunk0420
import PrimeComplete.A118478Certificate.Block51Chunk0421
import PrimeComplete.A118478Certificate.Block51Chunk0422
import PrimeComplete.A118478Certificate.Block51Chunk0423

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0052 : IndexChecks block51Primes (2^183) block51Pre block51Post 832 848 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 832 (832+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0416
  · exact block51_chunk0417
  · exact block51_chunk0418
  · exact block51_chunk0419
  · exact block51_chunk0420
  · exact block51_chunk0421
  · exact block51_chunk0422
  · exact block51_chunk0423

end PrimeComplete.A118478Certificate.ThresholdTree
