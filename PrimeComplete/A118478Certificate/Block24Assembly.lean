import PrimeComplete.A118478Certificate.Block24Chunk00
import PrimeComplete.A118478Certificate.Block24Chunk01
import PrimeComplete.A118478Certificate.Block24Chunk02
import PrimeComplete.A118478Certificate.Block24Chunk03
import PrimeComplete.A118478Certificate.Block24Chunk04
import PrimeComplete.A118478Certificate.Block24Chunk05
import PrimeComplete.A118478Certificate.Block24Chunk06
import PrimeComplete.A118478Certificate.Block24Chunk07
import PrimeComplete.A118478Certificate.Block24Chunk08
import PrimeComplete.A118478Certificate.Block24Chunk09
import PrimeComplete.A118478Certificate.Block24Chunk10
import PrimeComplete.A118478Certificate.Block24Chunk11
import PrimeComplete.A118478Certificate.Block24Chunk12
import PrimeComplete.A118478Certificate.Block24Chunk13
import PrimeComplete.A118478Certificate.Block24Chunk14
import PrimeComplete.A118478Certificate.Block24Chunk15

namespace PrimeComplete.A118478Certificate.ThresholdTree

theorem block24_indexed : (2 : ℕ)^86 < A118478 24 := by
  apply indexed_range_exclusion block24_support block24_pre_valid block24_post_valid
  rw [block24_depth]
  change IndexChecks block24Primes (2^86) block24Pre block24Post 0 (0+16*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block24_chunk00
  · exact block24_chunk01
  · exact block24_chunk02
  · exact block24_chunk03
  · exact block24_chunk04
  · exact block24_chunk05
  · exact block24_chunk06
  · exact block24_chunk07
  · exact block24_chunk08
  · exact block24_chunk09
  · exact block24_chunk10
  · exact block24_chunk11
  · exact block24_chunk12
  · exact block24_chunk13
  · exact block24_chunk14
  · exact block24_chunk15

end PrimeComplete.A118478Certificate.ThresholdTree
