import PrimeComplete.PerOrderCertificate
import PrimeComplete.Track1.PrimorialGrowth

/-!
# Macroscopic Red Queen deficit

The acquisition floor is primorial divisibility, and the smoothness
ceiling is A002072. No permanent separation is assumed.
-/
namespace PrimeComplete.Track1.RedQueen

open scoped BigOperators

theorem primeSupport_succ (r : ℕ) :
    primeSupport (r+1) = insert (Nat.nth Nat.Prime r) (primeSupport r) := by
  classical
  have hnot : Nat.nth Nat.Prime r ∉ primeSupport r := by
    simp [mem_primeSupport]
  have hsub : insert (Nat.nth Nat.Prime r) (primeSupport r) ⊆ primeSupport (r+1) := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact mem_primeSupport.mpr
        ⟨Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega),
          Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime r⟩
    · obtain ⟨hlt,hp⟩ := mem_primeSupport.mp hp
      exact mem_primeSupport.mpr ⟨hlt.trans
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)),hp⟩
  have hcard : (primeSupport (r+1)).card ≤
      (insert (Nat.nth Nat.Prime r) (primeSupport r)).card := by
    rw [Finset.card_insert_of_notMem hnot,primeSupport_card,primeSupport_card]
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

theorem primorial_succ (r : ℕ) :
    primorial (r+1) = primorial r * Nat.nth Nat.Prime r := by
  classical
  have hnot : Nat.nth Nat.Prime r ∉ primeSupport r := by
    simp [mem_primeSupport]
  unfold primorial
  rw [primeSupport_succ,Finset.prod_insert hnot,mul_comm]

theorem primorialLog_eq (r : ℕ) :
    LatticeCounting.primorialLog r = Real.log (primorial r : ℝ) := by
  induction r with
  | zero =>
    have he : primeSupport 0 = ∅ := Finset.card_eq_zero.mp (primeSupport_card 0)
    simp [LatticeCounting.primorialLog,primorial,he]
  | succ r ih =>
    rw [LatticeCounting.primorialLog,Fin.sum_univ_castSucc,primorial_succ,
      Nat.cast_mul,Real.log_mul (by exact_mod_cast (primorial_order_pos r).ne')
        (by exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime r).ne_zero)]
    change LatticeCounting.primorialLog r + Real.log (Nat.nth Nat.Prime r : ℝ) = _
    rw [ih]

theorem smoothPairs_mono {r s : ℕ} (hrs : r ≤ s) : smoothPairs r ⊆ smoothPairs s := by
  intro m hm
  apply smoothPairs_iff.mpr
  intro p hp hd
  have h := mem_primeSupport.mp (smoothPairs_iff.mp hm p hp hd)
  exact mem_primeSupport.mpr
    ⟨h.1.trans_le ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hrs),h.2⟩

theorem smooth_ceiling_mono {r s : ℕ} (hr : 0 < r) (hrs : r ≤ s) :
    A002072 r ≤ A002072 s :=
  le_A002072_of_smooth (smoothPairs_mono hrs (A002072_is_smooth hr))

/-- Logarithmic mass of the largest smooth consecutive product. -/
noncomputable def ceilingMass (r : ℕ) : ℝ :=
  Real.log ((A002072 r * (A002072 r+1) : ℕ) : ℝ)

/-- Positive deficit means that even the primorial floor cannot be reached. -/
noncomputable def deficit (r : ℕ) : ℝ :=
  LatticeCounting.primorialLog r - ceilingMass r

theorem ceiling_pos {r : ℕ} (hr : 0 < r) : 0 < A002072 r :=
  smoothPairs_pos (A002072_is_smooth hr)

theorem deficit_pos_iff {r : ℕ} (hr : 0 < r) :
    0 < deficit r ↔ A002072 r*(A002072 r+1) < primorial r := by
  unfold deficit ceilingMass
  rw [primorialLog_eq,sub_pos]
  have hpos : 0 < A002072 r*(A002072 r+1) := Nat.mul_pos (ceiling_pos hr) (by omega)
  rw [Real.log_lt_log_iff (by exact_mod_cast hpos)
    (by exact_mod_cast primorial_order_pos r)]
  norm_cast

theorem wallAt_of_deficit_pos {r : ℕ} (hr : 0 < r) (h : 0 < deficit r) :
    wallAt r := by
  have hd := (deficit_pos_iff hr).mp h
  have ha := A118478_is_admissible r
  have hle := Nat.le_of_dvd (Nat.mul_pos ha.1 (by omega)) ha.2
  change A002072 r < A118478 r
  by_contra! hnot
  have hmul : A118478 r*(A118478 r+1) ≤ A002072 r*(A002072 r+1) :=
    Nat.mul_le_mul hnot (by omega)
  omega

theorem deficit_excludes {r m : ℕ} (hr : 0 < r) (h : 0 < deficit r) :
    ¬ primeComplete r m :=
  wallAt_excludes_primeComplete (wallAt_of_deficit_pos hr h)

/-- The exact race between acquisition cost and smoothness growth. -/
theorem deficit_increment (r : ℕ) :
    deficit (r+1) - deficit r =
      Real.log (Nat.nth Nat.Prime r : ℝ) -
        (ceilingMass (r+1)-ceilingMass r) := by
  unfold deficit
  rw [primorialLog_eq,primorialLog_eq,primorial_succ,Nat.cast_mul,
    Real.log_mul (by exact_mod_cast (primorial_order_pos r).ne')
      (by exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime r).ne_zero)]
  ring

theorem deficit_plateau {r : ℕ} (h : A002072 (r+1) = A002072 r) :
    deficit (r+1) = deficit r + Real.log (Nat.nth Nat.Prime r : ℝ) := by
  have hi := deficit_increment r
  unfold ceilingMass at hi
  rw [h] at hi
  linarith

/-- A sufficient (not necessary) no-reentry condition: the ceiling
increment never exceeds the new prime's acquisition cost. -/
def IncrementDominanceFrom (R : ℕ) : Prop :=
  ∀ r : ℕ, R ≤ r →
    ceilingMass (r+1)-ceilingMass r ≤ Real.log (Nat.nth Nat.Prime r : ℝ)

theorem deficit_monotone_from {R : ℕ} (h : IncrementDominanceFrom R)
    {r : ℕ} (hr : R ≤ r) : deficit R ≤ deficit r := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hr
  induction n with
  | zero => simp
  | succ n ih =>
    have hi := deficit_increment (R+n)
    have hg := h (R+n) (by omega)
    have hstep : deficit (R+n) ≤ deficit (R+n+1) := by linarith
    exact (ih (by omega)).trans hstep

theorem wallFrom_of_incrementDominance {R : ℕ} (hR : 0 < R)
    (hd : 0 < deficit R) (h : IncrementDominanceFrom R) :
    PellCertificate.wallFrom R := by
  intro r hr
  exact wallAt_of_deficit_pos (by omega)
    (hd.trans_le (deficit_monotone_from h (by omega)))

theorem terminal_of_incrementDominance {R : ℕ} (hR : 0 < R)
    (hd : 0 < deficit R) (h : IncrementDominanceFrom R)
    (small : PellCertificate.OrderBound R 633555) : Brocard.TerminalPairBound :=
  PellCertificate.terminalPairBound_of_wallFrom (wallFrom_of_incrementDominance hR hd h) small

end PrimeComplete.Track1.RedQueen
