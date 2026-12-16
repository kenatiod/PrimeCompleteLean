import PrimeComplete.Track1.ChebyshevPrimeTable

namespace PrimeComplete.R17
open scoped BigOperators

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem pilot_count_2839_2903 : Nat.count (fun i => Nat.Prime (2839+i)) 64 = 7 := by
  rw [prime_count_block_eq (by norm_num : 2839+64 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem pilot_product_2839_2903 :
    (∏ p ∈ (Finset.Ico 2839 2903).filter Nat.Prime, p) = 1595288076305105621584141 := by
  rw [prime_product_block_eq (by norm_num : 2903 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem pilot_count_3825_3889 : Nat.count (fun i => Nat.Prime (3825+i)) 64 = 7 := by
  rw [prime_count_block_eq (by norm_num : 3825+64 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem pilot_product_3825_3889 :
    (∏ p ∈ (Finset.Ico 3825 3889).filter Nat.Prime, p) = 12717381075501997926067243 := by
  rw [prime_product_block_eq (by norm_num : 3889 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem pilot_count_3889_3908 : Nat.count (fun i => Nat.Prime (3889+i)) 19 = 2 := by
  rw [prime_count_block_eq (by norm_num : 3889+19 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem pilot_product_3889_3908 :
    (∏ p ∈ (Finset.Ico 3889 3908).filter Nat.Prime, p) = 15194323 := by
  rw [prime_product_block_eq (by norm_num : 3908 ≤ 3969)]
  decide +kernel

end PrimeComplete.R17
