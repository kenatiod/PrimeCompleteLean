import PrimeComplete.A118478Certificate.Block51Chunk3976
import PrimeComplete.A118478Certificate.Block51Chunk3977
import PrimeComplete.A118478Certificate.Block51Chunk3978
import PrimeComplete.A118478Certificate.Block51Chunk3979
import PrimeComplete.A118478Certificate.Block51Chunk3980
import PrimeComplete.A118478Certificate.Block51Chunk3981
import PrimeComplete.A118478Certificate.Block51Chunk3982
import PrimeComplete.A118478Certificate.Block51Chunk3983

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0497 : IndexChecks block51Primes (2^183) block51Pre block51Post 7952 7968 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7952 (7952+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3976
  · exact block51_chunk3977
  · exact block51_chunk3978
  · exact block51_chunk3979
  · exact block51_chunk3980
  · exact block51_chunk3981
  · exact block51_chunk3982
  · exact block51_chunk3983

end PrimeComplete.A118478Certificate.ThresholdTree
