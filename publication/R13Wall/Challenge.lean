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

theorem diagonal_tail (h : Diagonal) : ∀ r : ℕ, 30 ≤ r → WallAt r := by
  sorry

theorem diagonal_wall (h : Diagonal) (pre : Prefix) : Wall := by
  sorry

theorem wall_catalogue (cert : R13) (hw : Wall) : starts = catalogue := by
  sorry

theorem diagonal_catalogue (cert : R13) (h : Diagonal) (pre : Prefix) : starts = catalogue := by
  sorry


/-- Indices of smoothness cutoffs attained in the half-open interval. -/
def levels (n : ℕ) : Set ℕ :=
  {k | 0 < k ∧ ∃ m, Smooth k m ∧ P n ≤ m*(m+1) ∧ m*(m+1) < P (n+1)}

noncomputable def A402105 (n : ℕ) : ℕ := sInf (levels n)

theorem levels_nonempty (n : ℕ) (hn : 30 ≤ n) : (levels n).Nonempty := by
  sorry

theorem diagonal_iff : Diagonal ↔ ∀ n : ℕ, 30 ≤ n → n < A402105 n := by
  sorry

theorem oeis_chain (h : ∀ n : ℕ, 30 ≤ n → n < A402105 n) (pre : Prefix) (cert : R13) :
    Wall ∧ starts = catalogue := by
  sorry


/-- These obligations concern only products strictly below P 30. -/
def Small (m : ℕ) : Prop := m*(m+1) < P 30
def SmoothCap (r c : ℕ) : Prop := ∀ m, Small m → Smooth r m → m < c
def RootFloor (r c : ℕ) : Prop := ∀ a, Small a → Root r a → c ≤ a

def BlockInputs : Prop :=
  (SmoothCap 14 500000000000 ∧ RootFloor 14 500000000000) ∧
  (SmoothCap 16 2000000000000 ∧ RootFloor 15 2000000000000) ∧
  (SmoothCap 19 3000000000000000 ∧ RootFloor 17 3000000000000000) ∧
  (SmoothCap 21 600000000000000000000 ∧ RootFloor 20 600000000000000000000) ∧
  (∀ a, Small a → Root 22 a → False)

theorem prefix_of_blocks (h : BlockInputs) : Prefix := by
  sorry

theorem oeis_of_blocks (h : ∀ n : ℕ, 30 ≤ n → n < A402105 n)
    (blocks : BlockInputs) (cert : R13) : Wall ∧ starts = catalogue := by
  sorry

end R13Wall
