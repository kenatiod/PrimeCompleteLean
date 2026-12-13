import PrimeComplete.A118478Certificate.Block27Chunk00
import PrimeComplete.A118478Certificate.Block27Chunk01
import PrimeComplete.A118478Certificate.Block27Chunk02
import PrimeComplete.A118478Certificate.Block27Chunk03
import PrimeComplete.A118478Certificate.Block27Chunk04
import PrimeComplete.A118478Certificate.Block27Chunk05
import PrimeComplete.A118478Certificate.Block27Chunk06
import PrimeComplete.A118478Certificate.Block27Chunk07
import PrimeComplete.A118478Certificate.Block27Chunk08
import PrimeComplete.A118478Certificate.Block27Chunk09
import PrimeComplete.A118478Certificate.Block27Chunk10
import PrimeComplete.A118478Certificate.Block27Chunk11
import PrimeComplete.A118478Certificate.Block27Chunk12
import PrimeComplete.A118478Certificate.Block27Chunk13
import PrimeComplete.A118478Certificate.Block27Chunk14
import PrimeComplete.A118478Certificate.Block27Chunk15

namespace PrimeComplete.A118478Certificate.ThresholdTree

theorem block27_indexed : (2 : ℕ)^91 < A118478 27 := by
  apply indexed_range_exclusion block27_support block27_pre_valid block27_post_valid
  rw [block27_depth]
  change IndexChecks block27Primes (2^91) block27Pre block27Post 0 (0+16*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block27_chunk00
  · exact block27_chunk01
  · exact block27_chunk02
  · exact block27_chunk03
  · exact block27_chunk04
  · exact block27_chunk05
  · exact block27_chunk06
  · exact block27_chunk07
  · exact block27_chunk08
  · exact block27_chunk09
  · exact block27_chunk10
  · exact block27_chunk11
  · exact block27_chunk12
  · exact block27_chunk13
  · exact block27_chunk14
  · exact block27_chunk15

end PrimeComplete.A118478Certificate.ThresholdTree
