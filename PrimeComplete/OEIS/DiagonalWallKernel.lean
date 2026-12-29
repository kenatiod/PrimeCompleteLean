import PrimeComplete.OEIS.DiagonalWall
import PrimeComplete.OEIS.A141399Kernel

namespace PrimeComplete.OEIS
open Track0.KernelSieve

theorem exact_catalogue_of_diagonal (h : Diagonal30) (low : BoundedWall 30) :
    A141399 = (knownStarts.toFinset : Set ℕ) ∧
    A141399.ncard = 28 ∧ IsGreatest A141399 633555 := by
  have hw := wall_of_diagonal h low
  exact ⟨A141399_kernel_closure_of_wall hw, A141399_kernel_card_of_wall hw,
    A141399_kernel_greatest_of_wall hw⟩

theorem exact_catalogue_of_diagonal_crt22 (h : Diagonal30) (low : BoundedWall 22)
    (floor22 : primorial 30 ≤ A118478 22 * (A118478 22 + 1)) :
    A141399 = (knownStarts.toFinset : Set ℕ) ∧
    A141399.ncard = 28 ∧ IsGreatest A141399 633555 := by
  have hw := wall_of_diagonal_crt22 h low floor22
  exact ⟨A141399_kernel_closure_of_wall hw, A141399_kernel_card_of_wall hw,
    A141399_kernel_greatest_of_wall hw⟩

#print axioms A141399_order_le_13_eq_catalogue
#print axioms no_primeComplete_order_nine_through_thirteen
#print axioms A141399_new_start_order_ge_fourteen
#print axioms wall_tail_of_diagonal
#print axioms wall_of_diagonal
#print axioms wall_of_diagonal_crt22
#print axioms A141399_kernel_closure_of_wall
#print axioms exact_catalogue_of_diagonal
#print axioms exact_catalogue_of_diagonal_crt22

end PrimeComplete.OEIS
