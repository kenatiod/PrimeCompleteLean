import Cap14
import Cap16
open R13Wall

theorem cap14_explicit :
    ∀ m : ℕ, m*(m+1) < 31610054640417607788145206291543662493274686990 →
    (0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m*(m+1) → p < 47) → m < 500000000000 := by
  have h := cap14
  unfold SmoothCap R13Wall.Small Smooth at h
  rw [value30, nth14] at h
  exact h

theorem cap16_explicit :
    ∀ m : ℕ, m*(m+1) < 31610054640417607788145206291543662493274686990 →
    (0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m*(m+1) → p < 59) → m < 2000000000000 := by
  have h := cap16
  unfold SmoothCap R13Wall.Small Smooth at h
  rw [value30, nth16] at h
  exact h

set_option format.width 110
set_option pp.fullNames true
#eval IO.println "BEGIN_REVIEW"
#print R13Wall.P
#print R13Wall.Smooth
#print R13Wall.Root
#print R13Wall.Small
#print R13Wall.SmoothCap
#print R13Wall.RootFloor
#print R13Wall.Complete
#print R13Wall.catalogue
#print R13Wall.starts
#print R13Wall.R13
#print R13Wall.levels
#print R13Wall.A402105
#print R13Wall.Diagonal
#print R13Wall.WallAt
#print R13Wall.Wall
#print R13Wall.Prefix
#print R13Wall.BlockInputs
#print R13Wall.ceilingX
#print R13Wall.kernelAt
#print R13Wall.Safe
#print R13Wall.Region
#print R13Wall.ps14
#check @R13Wall.nth14
#check @R13Wall.value30
#check @R13Wall.mask_exists
#check @R13Wall.divisor_safe
#check @R13Wall.joinRegions
#check @R13Wall.strip
#check @R13Wall.smooth_support
#check @R13Wall.pell_band
#check @R13Wall.band_forces
#check @R13Wall.farey_forces
#check @R13Wall.cap_of_region
#check @R13Wall.from14
#check @R13Wall.below
#check @R13Wall.diagonal_tail
#check @R13Wall.diagonal_iff
#check @R13Wall.prefix_of_blocks
#check @R13Wall.diagonal_wall
#check @R13Wall.wall_catalogue
#check @R13Wall.oeis_chain
#check @R13Wall.oeis_of_blocks
#print R13Wall.wallRoots
#print R13Wall.wallCutoffs
#print R13Wall.A118478
#print R13Wall.A002072
#check @R13Wall.least_wallRoot
#check @R13Wall.wallAt_iff_least_comparison
#check @R13Wall.oeis_extrema_of_blocks
#check @cap16
#check @cap16_explicit
#check @cap14
#check @cap14_explicit
#eval IO.println "END_REVIEW"
#print axioms cap14
#print axioms cap14_explicit
#print axioms R13Wall.oeis_of_blocks
#print axioms cap16_explicit
#print axioms R13Wall.wallAt_iff_least_comparison
#print axioms R13Wall.oeis_extrema_of_blocks
