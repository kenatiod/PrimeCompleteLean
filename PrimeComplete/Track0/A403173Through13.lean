import PrimeComplete.A403173Data.Coverage

/-!
# OEIS A403173, orders 1 through 13

Every prime-complete block in any prime gap whose greatest prime factor
is at most 41 has length at most four. The restriction applies to the
product, independently of the index of the gap.

Generate Coverage with the pinned LC_Solver archive as described in
scripts/a403173_r13.py. The finite checks use Lean native computation.
-/

namespace PrimeComplete.Track0

theorem A403173_through_13 {r n x : ℕ} (hr : 0 < r)
    (h : (n,x) ∈ gapBlocks (Nat.nth Nat.Prime (r-1)) (Nat.nth Nat.Prime r))
    (hs : ∀ p : ℕ, p.Prime → p ∣ through n x → p ≤ 41) :
    x+1-n ≤ 4 :=
  R13.gap R13.coverage hr h hs

theorem composite_block_through_13 {n x : ℕ}
    (hc : CompositeInterval n x) (hpc : PC (through n x))
    (hs : ∀ p : ℕ, p.Prime → p ∣ through n x → p ≤ 41) :
    x+1-n ≤ 4 :=
  R13.exclusion R13.coverage hc hpc hs

end PrimeComplete.Track0
