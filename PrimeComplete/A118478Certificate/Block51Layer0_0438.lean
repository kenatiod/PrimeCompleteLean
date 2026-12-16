import PrimeComplete.A118478Certificate.Block51Chunk3504
import PrimeComplete.A118478Certificate.Block51Chunk3505
import PrimeComplete.A118478Certificate.Block51Chunk3506
import PrimeComplete.A118478Certificate.Block51Chunk3507
import PrimeComplete.A118478Certificate.Block51Chunk3508
import PrimeComplete.A118478Certificate.Block51Chunk3509
import PrimeComplete.A118478Certificate.Block51Chunk3510
import PrimeComplete.A118478Certificate.Block51Chunk3511

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0438 : IndexChecks block51Primes (2^183) block51Pre block51Post 7008 7024 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7008 (7008+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3504
  · exact block51_chunk3505
  · exact block51_chunk3506
  · exact block51_chunk3507
  · exact block51_chunk3508
  · exact block51_chunk3509
  · exact block51_chunk3510
  · exact block51_chunk3511

end PrimeComplete.A118478Certificate.ThresholdTree
