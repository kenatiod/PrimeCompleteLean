import PrimeComplete.A118478Certificate.Block35Chunk00
import PrimeComplete.A118478Certificate.Block35Chunk01
import PrimeComplete.A118478Certificate.Block35Chunk02
import PrimeComplete.A118478Certificate.Block35Chunk03
import PrimeComplete.A118478Certificate.Block35Chunk04
import PrimeComplete.A118478Certificate.Block35Chunk05
import PrimeComplete.A118478Certificate.Block35Chunk06
import PrimeComplete.A118478Certificate.Block35Chunk07
import PrimeComplete.A118478Certificate.Block35Chunk08
import PrimeComplete.A118478Certificate.Block35Chunk09
import PrimeComplete.A118478Certificate.Block35Chunk10
import PrimeComplete.A118478Certificate.Block35Chunk11
import PrimeComplete.A118478Certificate.Block35Chunk12
import PrimeComplete.A118478Certificate.Block35Chunk13
import PrimeComplete.A118478Certificate.Block35Chunk14
import PrimeComplete.A118478Certificate.Block35Chunk15
import PrimeComplete.A118478Certificate.Block35Chunk16
import PrimeComplete.A118478Certificate.Block35Chunk17
import PrimeComplete.A118478Certificate.Block35Chunk18
import PrimeComplete.A118478Certificate.Block35Chunk19
import PrimeComplete.A118478Certificate.Block35Chunk20
import PrimeComplete.A118478Certificate.Block35Chunk21
import PrimeComplete.A118478Certificate.Block35Chunk22
import PrimeComplete.A118478Certificate.Block35Chunk23
import PrimeComplete.A118478Certificate.Block35Chunk24
import PrimeComplete.A118478Certificate.Block35Chunk25
import PrimeComplete.A118478Certificate.Block35Chunk26
import PrimeComplete.A118478Certificate.Block35Chunk27
import PrimeComplete.A118478Certificate.Block35Chunk28
import PrimeComplete.A118478Certificate.Block35Chunk29
import PrimeComplete.A118478Certificate.Block35Chunk30
import PrimeComplete.A118478Certificate.Block35Chunk31

namespace PrimeComplete.A118478Certificate.ThresholdTree

theorem block35_indexed : (2 : ℕ)^125 < A118478 35 := by
  apply indexed_range_exclusion block35_support block35_pre_valid block35_post_valid
  rw [block35_depth]
  change IndexChecks block35Primes (2^125) block35Pre block35Post 0 (0+32*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block35_chunk00
  · exact block35_chunk01
  · exact block35_chunk02
  · exact block35_chunk03
  · exact block35_chunk04
  · exact block35_chunk05
  · exact block35_chunk06
  · exact block35_chunk07
  · exact block35_chunk08
  · exact block35_chunk09
  · exact block35_chunk10
  · exact block35_chunk11
  · exact block35_chunk12
  · exact block35_chunk13
  · exact block35_chunk14
  · exact block35_chunk15
  · exact block35_chunk16
  · exact block35_chunk17
  · exact block35_chunk18
  · exact block35_chunk19
  · exact block35_chunk20
  · exact block35_chunk21
  · exact block35_chunk22
  · exact block35_chunk23
  · exact block35_chunk24
  · exact block35_chunk25
  · exact block35_chunk26
  · exact block35_chunk27
  · exact block35_chunk28
  · exact block35_chunk29
  · exact block35_chunk30
  · exact block35_chunk31

end PrimeComplete.A118478Certificate.ThresholdTree
