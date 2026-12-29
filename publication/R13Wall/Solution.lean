module
public import Mathlib
@[expose] public section

namespace R13Wall

noncomputable def P (r : ℕ) : ℕ := ∏ i ∈ Finset.range r, Nat.nth Nat.Prime i

def Smooth (r m : ℕ) : Prop :=
  0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m*(m+1) → p < Nat.nth Nat.Prime r

def Root (r m : ℕ) : Prop := 0 < m ∧ P r ∣ m*(m+1)

def Complete (r m : ℕ) : Prop := 0 < r ∧ Smooth r m ∧ Root r m

def starts : Set ℕ := {m | ∃ r, Complete r m}

def catalogue : Set ℕ :=
  {1, 2, 3, 5, 8, 9, 14, 15, 20, 24, 35, 80, 125, 224, 384, 440,
   539, 714, 1715, 2079, 2400, 3024, 4374, 9800, 12375, 123200,
   194480, 633555}

def R13 : Prop := {m : ℕ | ∃ r ≤ 13, Complete r m} = catalogue

/-- No n-smooth pair in interval n for n ≥ 30. -/
def Diagonal : Prop :=
  ∀ n m : ℕ, 30 ≤ n → Smooth n m → P n ≤ m*(m+1) → m*(m+1) < P (n+1) → False

def WallAt (r : ℕ) : Prop := ∀ m a : ℕ, Smooth r m → Root r a → m < a
def Wall : Prop := ∀ r : ℕ, 13 < r → WallAt r

def Prefix : Prop :=
  ∀ r m a : ℕ, 13 < r → r < 30 → Smooth r m → Root r a →
    m*(m+1) < P 30 → m < a

theorem below (h : Diagonal) (s m : ℕ) (hs : 30 ≤ s)
    {r : ℕ} (hr : r ≤ s) (hm : Smooth r m) : m*(m+1) < P s := by
  by_contra hn
  have allLower : ∀ k : ℕ, P (s+k) ≤ m*(m+1) := by
    intro k
    induction k with
    | zero => exact Nat.le_of_not_gt hn
    | succ k ih =>
      have hsm : Smooth (s+k) m := by
        refine ⟨hm.1, ?_⟩
        intro p hp hd
        exact (hm.2 p hp hd).trans_le
          ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
            (show r ≤ s+k by omega))
      exact Nat.le_of_not_gt (h (s+k) m (by omega) hsm ih)
  let t := m*(m+1)
  have hd : Nat.nth Nat.Prime t ∣ P (s+t) := by
    unfold P
    exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (show t < s+t by omega))
  have hp : 0 < P (s+t) := by
    unfold P
    exact Finset.prod_pos (fun i _ => (Nat.prime_nth_prime i).pos)
  have hu : Nat.nth Nat.Prime t ≤ t := (Nat.le_of_dvd hp hd).trans (allLower t)
  have := Nat.add_two_le_nth_prime t
  omega

theorem diagonal_tail (h : Diagonal) : ∀ r : ℕ, 30 ≤ r → WallAt r := by
  intro r hr m a hm ha
  by_contra hn
  have he : a ≤ m := by omega
  have hp := Nat.mul_pos ha.1 (Nat.succ_pos a)
  have hlo : P r ≤ m*(m+1) :=
    (Nat.le_of_dvd hp ha.2).trans (Nat.mul_le_mul he (Nat.succ_le_succ he))
  exact (not_le_of_gt (below h r m hr le_rfl hm)) hlo

theorem diagonal_wall (h : Diagonal) (pre : Prefix) : Wall := by
  intro r hr
  by_cases ht : 30 ≤ r
  · exact diagonal_tail h r ht
  intro m a hm ha
  exact pre r m a hr (by omega) hm ha (below h 30 m le_rfl (by omega) hm)

theorem wall_catalogue (cert : R13) (hw : Wall) : starts = catalogue := by
  unfold R13 at cert
  rw [← cert]
  ext m
  constructor
  · rintro ⟨r, hc⟩
    refine ⟨r, ?_, hc⟩
    by_contra hn
    exact (lt_irrefl m) (hw r (by omega) m m hc.2.1 hc.2.2)
  · rintro ⟨r, _, hc⟩
    exact ⟨r, hc⟩

theorem diagonal_catalogue (cert : R13) (h : Diagonal) (pre : Prefix) : starts = catalogue := by
  exact wall_catalogue cert (diagonal_wall h pre)


/-- Indices of smoothness cutoffs attained in the half-open interval. -/
def levels (n : ℕ) : Set ℕ :=
  {k | 0 < k ∧ ∃ m, Smooth k m ∧ P n ≤ m*(m+1) ∧ m*(m+1) < P (n+1)}

noncomputable def A402105 (n : ℕ) : ℕ := sInf (levels n)

theorem levels_nonempty (n : ℕ) (hn : 30 ≤ n) : (levels n).Nonempty := by
  let a := Nat.sqrt (P n)
  have hp : 0 < P n := Finset.prod_pos (fun i _ => (Nat.prime_nth_prime i).pos)
  have hsq : a*a ≤ P n := Nat.sqrt_le _
  have hu : P n < (a+1)*(a+1) := Nat.lt_succ_sqrt _
  have ha : 1 ≤ a := by
    by_contra hh
    have hz : a = 0 := by omega
    rw [hz] at hu
    omega
  have hlin : a ≤ a*a := by nlinarith
  have hbig : 7 * P n ≤ P (n+1) := by
    unfold P
    rw [Finset.prod_range_succ, mul_comm 7]
    exact Nat.mul_le_mul_left _ (by have := Nat.add_two_le_nth_prime n; omega)
  let m := a+1
  let k := m*(m+1)
  have hk : 0 < k := Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos m)
  refine ⟨k, hk, m, ⟨Nat.succ_pos a, ?_⟩, ?_, ?_⟩
  · intro p _ hd
    exact lt_of_le_of_lt (Nat.le_of_dvd hk hd)
      (by have := Nat.add_two_le_nth_prime k; omega)
  · unfold m
    nlinarith
  · unfold m
    nlinarith

theorem diagonal_iff : Diagonal ↔ ∀ n : ℕ, 30 ≤ n → n < A402105 n := by
  constructor
  · intro h n hn
    have ht : A402105 n ∈ levels n := Nat.sInf_mem (levels_nonempty n hn)
    obtain ⟨_, m, hm, lo, hi⟩ := ht
    by_contra hle
    apply h n m hn _ lo hi
    refine ⟨hm.1, ?_⟩
    intro p hp hd
    exact (hm.2 p hp hd).trans_le
      ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.le_of_not_gt hle))
  · intro h n m hn hm lo hi
    have ht : n ∈ levels n := ⟨by omega, m, hm, lo, hi⟩
    exact (not_le_of_gt (h n hn)) (Nat.sInf_le ht)

theorem oeis_chain (h : ∀ n : ℕ, 30 ≤ n → n < A402105 n) (pre : Prefix) (cert : R13) :
    Wall ∧ starts = catalogue := by
  have hw := diagonal_wall (diagonal_iff.mpr h) pre
  exact ⟨hw, wall_catalogue cert hw⟩

end R13Wall
