import PrimeComplete.A118478Certificate.Block30Chunk00
import PrimeComplete.A118478Certificate.Block30Chunk01
import PrimeComplete.A118478Certificate.Block30Chunk02
import PrimeComplete.A118478Certificate.Block30Chunk03
import PrimeComplete.A118478Certificate.Block30Chunk04
import PrimeComplete.A118478Certificate.Block30Chunk05
import PrimeComplete.A118478Certificate.Block30Chunk06
import PrimeComplete.A118478Certificate.Block30Chunk07
import PrimeComplete.A118478Certificate.Block30Chunk08
import PrimeComplete.A118478Certificate.Block30Chunk09
import PrimeComplete.A118478Certificate.Block30Chunk10
import PrimeComplete.A118478Certificate.Block30Chunk11
import PrimeComplete.A118478Certificate.Block30Chunk12
import PrimeComplete.A118478Certificate.Block30Chunk13
import PrimeComplete.A118478Certificate.Block30Chunk14
import PrimeComplete.A118478Certificate.Block30Chunk15
import PrimeComplete.A118478Certificate.Block30Chunk16
import PrimeComplete.A118478Certificate.Block30Chunk17
import PrimeComplete.A118478Certificate.Block30Chunk18
import PrimeComplete.A118478Certificate.Block30Chunk19
import PrimeComplete.A118478Certificate.Block30Chunk20
import PrimeComplete.A118478Certificate.Block30Chunk21
import PrimeComplete.A118478Certificate.Block30Chunk22
import PrimeComplete.A118478Certificate.Block30Chunk23
import PrimeComplete.A118478Certificate.Block30Chunk24
import PrimeComplete.A118478Certificate.Block30Chunk25
import PrimeComplete.A118478Certificate.Block30Chunk26
import PrimeComplete.A118478Certificate.Block30Chunk27
import PrimeComplete.A118478Certificate.Block30Chunk28
import PrimeComplete.A118478Certificate.Block30Chunk29
import PrimeComplete.A118478Certificate.Block30Chunk30
import PrimeComplete.A118478Certificate.Block30Chunk31

namespace PrimeComplete.A118478Certificate.ThresholdTree

theorem block30_indexed : (2 : ℕ)^111 < A118478 30 := by
  apply indexed_range_exclusion block30_support block30_pre_valid block30_post_valid
  rw [block30_depth]
  change IndexChecks block30Primes (2^111) block30Pre block30Post 0 (0+32*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block30_chunk00
  · exact block30_chunk01
  · exact block30_chunk02
  · exact block30_chunk03
  · exact block30_chunk04
  · exact block30_chunk05
  · exact block30_chunk06
  · exact block30_chunk07
  · exact block30_chunk08
  · exact block30_chunk09
  · exact block30_chunk10
  · exact block30_chunk11
  · exact block30_chunk12
  · exact block30_chunk13
  · exact block30_chunk14
  · exact block30_chunk15
  · exact block30_chunk16
  · exact block30_chunk17
  · exact block30_chunk18
  · exact block30_chunk19
  · exact block30_chunk20
  · exact block30_chunk21
  · exact block30_chunk22
  · exact block30_chunk23
  · exact block30_chunk24
  · exact block30_chunk25
  · exact block30_chunk26
  · exact block30_chunk27
  · exact block30_chunk28
  · exact block30_chunk29
  · exact block30_chunk30
  · exact block30_chunk31

end PrimeComplete.A118478Certificate.ThresholdTree
