import PrimeComplete.OEIS.A141399Brocard
import PrimeComplete.Track1.EventualWall

/-! # Conditional termination of A141399

An eventual Wall at any finite order suffices, by Størmer's theorem.
This module uses no production certificate or finite catalogue.
-/
namespace PrimeComplete.OEIS

/-- All lower-order smooth pairs lie in the cutoff-order smooth set. -/
theorem smoothPairs_mono_order {r R : ℕ} (hr : r ≤ R) :
    smoothPairs r ⊆ smoothPairs R := by
  intro m hm
  apply smoothPairs_iff.mpr
  intro p hp hd
  have hs := mem_primeSupport.mp (smoothPairs_iff.mp hm p hp hd)
  exact mem_primeSupport.mpr
    ⟨hs.1.trans_le ((Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr hr), hp⟩

/-- An unspecified eventual cutoff already implies finiteness. -/
theorem A141399_finite_of_eventualWall
    (h : ∃ R : ℕ, ∀ r : ℕ, R < r → wallAt r) :
    A141399.Finite := by
  obtain ⟨R, hR⟩ := h
  apply (smoothPairs_finite R).subset
  intro m hm
  obtain ⟨r, _, hc⟩ := (pairPrimeComplete_iff_exists_order m).mp hm.2
  have hr : r ≤ R := by
    by_contra hn
    exact wallAt_excludes_primeComplete (hR r (by omega)) hc
  exact smoothPairs_mono_order hr hc.1

theorem A141399_finite_of_x1z (h : _root_.Track1.X1Z) :
    A141399.Finite :=
  A141399_finite_of_eventualWall (eventualWall_of_x1z h)

theorem A141399_finite_of_xyz (h : _root_.Track1.XYZ) :
    A141399.Finite :=
  A141399_finite_of_x1z (_root_.Track1.x1z_of_xyz h)

/-- A nonempty finite sequence of natural numbers has a greatest term. -/
theorem A141399_has_greatest_of_finite (h : A141399.Finite) :
    ∃ M : ℕ, IsGreatest A141399 M := by
  refine ⟨sSup A141399, A141399_nonempty.csSup_mem h, ?_⟩
  intro m hm
  exact le_csSup h.bddAbove hm

theorem A141399_has_greatest_of_x1z (h : _root_.Track1.X1Z) :
    ∃ M : ℕ, IsGreatest A141399 M :=
  A141399_has_greatest_of_finite (A141399_finite_of_x1z h)

theorem A141399_has_greatest_of_xyz (h : _root_.Track1.XYZ) :
    ∃ M : ℕ, IsGreatest A141399 M :=
  A141399_has_greatest_of_finite (A141399_finite_of_xyz h)

/-- An eventual Wall suffices for finiteness of Brocard solutions, without
requiring the Wall to begin at any specified order. -/
theorem brocard_finite_of_eventualWall
    (h : ∃ R : ℕ, ∀ r : ℕ, R < r → wallAt r) :
    {n : ℕ | ∃ x : ℕ, n.factorial + 1 = x ^ 2}.Finite :=
  brocard_finite_of_A141399_finite (A141399_finite_of_eventualWall h)

theorem brocard_finite_of_x1z (h : _root_.Track1.X1Z) :
    {n : ℕ | ∃ x : ℕ, n.factorial + 1 = x ^ 2}.Finite :=
  brocard_finite_of_A141399_finite (A141399_finite_of_x1z h)

theorem brocard_finite_of_xyz (h : _root_.Track1.XYZ) :
    {n : ℕ | ∃ x : ℕ, n.factorial + 1 = x ^ 2}.Finite :=
  brocard_finite_of_A141399_finite (A141399_finite_of_xyz h)

end PrimeComplete.OEIS
