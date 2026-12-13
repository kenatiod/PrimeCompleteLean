import PrimeComplete.A118478Certificate.Block22Chunk0
import PrimeComplete.A118478Certificate.Block22Chunk1
import PrimeComplete.A118478Certificate.Block22Chunk2
import PrimeComplete.A118478Certificate.Block22Chunk3

namespace PrimeComplete.A118478Certificate.ThresholdTree

theorem block22_indexed : (2 : ℕ)^73 < A118478 22 := by
  apply indexed_range_exclusion block22_support block22_pre_valid block22_post_valid
  rw [block22_depth]
  exact indexChecks_append (indexChecks_append block22_chunk0 block22_chunk1)
    (indexChecks_append block22_chunk2 block22_chunk3)

end PrimeComplete.A118478Certificate.ThresholdTree
