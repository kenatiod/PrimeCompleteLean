import PrimeComplete.OEIS.A402105

namespace PrimeComplete.OEIS

/-- The strengthened diagonal statement starts at interval 30. -/
def Diagonal30 : Prop := ∀ n : ℕ, 30 ≤ n → n < A402105 n

/-- A smooth start at level r cannot reach interval max(30,r) or higher. -/
theorem smooth_below_diagonal (h : Diagonal30) {r m : ℕ}
    (hm : m ∈ smoothPairs r) :
    m * (m + 1) < primorial (max 30 r) := by
  have hpos := smoothPairs_pos hm
  have hprod : 1 < m * (m + 1) := by nlinarith
  obtain ⟨n, lo, hi⟩ := exists_primorial_interval (show 0 < m * (m + 1) by omega)
  let p := _root_.Track1.greatestPrimeFactor (m * (m + 1))
  have hp : p.Prime := _root_.Track1.greatestPrimeFactor_prime hprod
  have hs := (smoothPairs_iff.mp hm) p hp
    (_root_.Track1.greatestPrimeFactor_dvd (n := m * (m + 1)))
  have hlt : p < Nat.nth Nat.Prime r := (mem_primeSupport.mp hs).1
  have he : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hp
  have hc : Nat.count Nat.Prime p < r := by
    by_contra hn
    have hu := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
      (show r ≤ Nat.count Nat.Prime p by omega)
    rw [he] at hu
    exact (not_le_of_gt hlt) hu
  have ha : A402105 n ≤ Nat.count Nat.Prime p + 1 := by
    unfold A402105
    apply Nat.sInf_le
    exact ⟨Nat.succ_pos _, m, lo, hi, he.symm⟩
  have hn : n + 1 ≤ max 30 r := by
    by_cases hn30 : 30 ≤ n
    · have := h n hn30
      omega
    · omega
  exact hi.trans_le (primorial_le_of_le hn)

/-- Orders 30 and above require no external finite search. -/
theorem wall_tail_of_diagonal (h : Diagonal30) {r : ℕ} (hr : 30 ≤ r) :
    A002072 r < A118478 r := by
  have ht := smooth_below_diagonal h (A002072_is_smooth (show 0 < r by omega))
  rw [max_eq_right hr] at ht
  have ha := A118478_is_admissible r
  have hp := Nat.mul_pos ha.1 (Nat.succ_pos (A118478 r))
  have hl := Nat.le_of_dvd hp ha.2
  by_contra hn
  have he : A118478 r ≤ A002072 r := by omega
  exact (not_le_of_gt ht) (hl.trans (Nat.mul_le_mul he (Nat.succ_le_succ he)))

/-- A finite bounded search only. No assertion about larger starts occurs here. -/
def BoundedWall (stop : ℕ) : Prop :=
  ∀ r m : ℕ, 13 < r → r < stop → m ∈ smoothPairs r →
    m * (m + 1) < primorial 30 → m < A118478 r

theorem wall_of_diagonal (h : Diagonal30) (low : BoundedWall 30) :
    ∀ r : ℕ, 13 < r → A002072 r < A118478 r := by
  intro r hr
  by_cases ht : 30 ≤ r
  · exact wall_tail_of_diagonal h ht
  have hs := A002072_is_smooth (show 0 < r by omega)
  apply low r _ hr (by omega) hs
  simpa only [max_eq_left (show r ≤ 30 by omega)] using smooth_below_diagonal h hs

/-- A single CRT cutoff reduces the finite smoothness checks to orders 14–21. -/
theorem wall_of_diagonal_crt22 (h : Diagonal30) (low : BoundedWall 22)
    (floor22 : primorial 30 ≤ A118478 22 * (A118478 22 + 1)) :
    ∀ r : ℕ, 13 < r → A002072 r < A118478 r := by
  apply wall_of_diagonal h
  intro r m hr ht hm hb
  by_cases hl : r < 22
  · exact low r m hr hl hm hb
  by_contra hn
  have he : A118478 22 ≤ m :=
    (A118478_mono (show 22 ≤ r by omega)).trans (by omega)
  exact (not_le_of_gt hb) (floor22.trans (Nat.mul_le_mul he (Nat.succ_le_succ he)))

end PrimeComplete.OEIS
