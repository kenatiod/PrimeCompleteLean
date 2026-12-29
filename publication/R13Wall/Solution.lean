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
    refine h n m hn ?_ lo hi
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

theorem root_down {s r a : ℕ} (hs : s ≤ r) (ha : Root r a) : Root s a := by
  refine ⟨ha.1, dvd_trans ?_ ha.2⟩
  clear ha
  induction r, hs using Nat.le_induction with
  | base => exact dvd_refl _
  | succ k _ ih =>
    unfold P
    rw [Finset.prod_range_succ]
    exact dvd_mul_of_dvd_left ih _

theorem cap_block {l r u c m a : ℕ}
    (hl : l ≤ r) (hu : r ≤ u) (hc : SmoothCap u c) (hf : RootFloor l c)
    (hm : Smooth r m) (ha : Root r a) (sm : Small m) (sa : Small a) : m < a := by
  have hh : Smooth u m := by
    refine ⟨hm.1, ?_⟩
    intro p hp hd
    exact (hm.2 p hp hd).trans_le
      ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hu)
  exact (hc m sm hh).trans_le (hf a sa (root_down hl ha))

theorem prefix_of_blocks (h : BlockInputs) : Prefix := by
  obtain ⟨b₁,b₂,b₃,b₄,stop⟩ := h
  intro r m a hr _ hm ha sm
  by_contra hn
  have he := Nat.le_of_not_gt hn
  have sa : Small a := lt_of_le_of_lt (Nat.mul_le_mul he (Nat.succ_le_succ he)) sm
  by_cases h14 : r ≤ 14
  · exact hn (cap_block (by omega) h14 b₁.1 b₁.2 hm ha sm sa)
  by_cases h16 : r ≤ 16
  · exact hn (cap_block (by omega) h16 b₂.1 b₂.2 hm ha sm sa)
  by_cases h19 : r ≤ 19
  · exact hn (cap_block (by omega) h19 b₃.1 b₃.2 hm ha sm sa)
  by_cases h21 : r ≤ 21
  · exact hn (cap_block (by omega) h21 b₄.1 b₄.2 hm ha sm sa)
  exact stop a sa (root_down (by omega) ha)

theorem oeis_of_blocks (h : ∀ n : ℕ, 30 ≤ n → n < A402105 n)
    (blocks : BlockInputs) (cert : R13) : Wall ∧ starts = catalogue := by
  exact oeis_chain h (prefix_of_blocks blocks) cert



/-- Integer squares on either side of u² differ from it by at least u. -/
theorem squares_gap {u v : ℕ} (lo : u*u < v*v + u) (hi : v*v < u*u + u) :
    u = v := by
  rcases lt_trichotomy u v with h | h | h
  · have := Nat.mul_le_mul (Nat.succ_le_of_lt h) (Nat.succ_le_of_lt h)
    nlinarith
  · exact h
  · have := Nat.mul_le_mul (Nat.succ_le_of_lt h) (Nat.succ_le_of_lt h)
    nlinarith

/-- One reduced rational a/b excludes every positive Pell point in a band.
No continued-fraction theorem or floating-point estimate is a premise. -/
theorem pell_band {D a b N H X Y : ℕ}
    (hd : 0 < D) (hb : 0 < b) (cop : Nat.Coprime b a)
    (lower : D*b*b ≤ a*a + N) (upper : a*a ≤ D*b*b + N)
    (nonunit : a*a ≠ D*b*b + 1)
    (err : 2*N*H < b*D)
    (left : 2*b < X) (right : X ≤ H)
    (pell : X*X = D*Y*Y + 1) : False := by
  have xp : 0 < X := by omega
  have e₁ : 2*(b*b) < b*X := by
    nlinarith [Nat.mul_lt_mul_of_pos_left left hb]
  have e₂ : 2*(N*(Y*Y)) < b*X := by
    by_contra hn
    have hm := Nat.mul_le_mul_right D (Nat.le_of_not_gt hn)
    apply (not_lt_of_ge hm)
    calc
      _ = 2*N*(D*Y*Y) := by ring
      _ ≤ 2*N*(H*X) := Nat.mul_le_mul_left _ (by
        have := Nat.mul_le_mul_right X right
        omega)
      _ = 2*N*H*X := by ring
      _ < b*D*X := Nat.mul_lt_mul_of_pos_right err xp
      _ = _ := by ring
  have eq : b*X = a*Y := by
    apply squares_gap
    · nlinarith only [e₁, e₂, Nat.mul_le_mul_right (Y*Y) lower,
        congrArg (fun z => b*b*z) pell]
    · nlinarith only [e₁, e₂, Nat.mul_le_mul_right (Y*Y) upper,
        congrArg (fun z => b*b*z) pell, Nat.zero_le (b*b)]
  have hy : 0 < Y := by
    by_contra! h
    have hz : Y = 0 := by omega
    rw [hz, mul_zero] at eq
    exact (Nat.ne_of_gt (Nat.mul_pos hb xp)) eq
  have dv : b ∣ Y := cop.dvd_of_dvd_mul_left ⟨X, eq.symm⟩
  have le := Nat.le_of_dvd hy dv
  have iden : a*a*(Y*Y) = D*b*b*(Y*Y) + b*b := by
    calc
      _ = (a*Y)*(a*Y) := by ring
      _ = b*b*(X*X) := by rw [← eq]; ring
      _ = _ := by rw [pell]; ring
  apply nonunit
  rcases lt_trichotomy (a*a) (D*b*b+1) with h|h|h
  · have hh : a*a ≤ D*b*b := by omega
    nlinarith only [iden, Nat.mul_le_mul_right (Y*Y) hh, Nat.mul_pos hb hb]
  · exact h
  · nlinarith only [iden, Nat.mul_le_mul le le,
      Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos hy hy)]


theorem band_forces {D a b N H X Y : ℕ}
    (hd : 0 < D) (hb : 0 < b) (cop : Nat.Coprime b a)
    (lower : D*b*b ≤ a*a + N) (upper : a*a ≤ D*b*b + N)
    (err : 2*N*H < b*D)
    (left : 2*b < X) (right : X ≤ H)
    (pell : X*X = D*Y*Y + 1) : a*a = D*b*b + 1 ∧ X = a := by
  have xp : 0 < X := by omega
  have e₁ : 2*(b*b) < b*X := by
    nlinarith [Nat.mul_lt_mul_of_pos_left left hb]
  have e₂ : 2*(N*(Y*Y)) < b*X := by
    by_contra hn
    have hm := Nat.mul_le_mul_right D (Nat.le_of_not_gt hn)
    apply (not_lt_of_ge hm)
    calc
      _ = 2*N*(D*Y*Y) := by ring
      _ ≤ 2*N*(H*X) := Nat.mul_le_mul_left _ (by
        have := Nat.mul_le_mul_right X right
        omega)
      _ = 2*N*H*X := by ring
      _ < b*D*X := Nat.mul_lt_mul_of_pos_right err xp
      _ = _ := by ring
  have eq : b*X = a*Y := by
    apply squares_gap
    · nlinarith only [e₁, e₂, Nat.mul_le_mul_right (Y*Y) lower,
        congrArg (fun z => b*b*z) pell]
    · nlinarith only [e₁, e₂, Nat.mul_le_mul_right (Y*Y) upper,
        congrArg (fun z => b*b*z) pell, Nat.zero_le (b*b)]
  have hy : 0 < Y := by
    by_contra! h
    have hz : Y = 0 := by omega
    rw [hz, mul_zero] at eq
    exact (Nat.ne_of_gt (Nat.mul_pos hb xp)) eq
  have dv : b ∣ Y := cop.dvd_of_dvd_mul_left ⟨X, eq.symm⟩
  have le := Nat.le_of_dvd hy dv
  have iden : a*a*(Y*Y) = D*b*b*(Y*Y) + b*b := by
    calc
      _ = (a*Y)*(a*Y) := by ring
      _ = b*b*(X*X) := by rw [← eq]; ring
      _ = _ := by rw [pell]; ring
  have unit : a*a = D*b*b + 1 := by
    rcases lt_trichotomy (a*a) (D*b*b+1) with h|h|h
    · have hh : a*a ≤ D*b*b := by omega
      nlinarith only [iden, Nat.mul_le_mul_right (Y*Y) hh, Nat.mul_pos hb hb]
    · exact h
    · nlinarith only [iden, Nat.mul_le_mul le le,
        Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos hy hy)]
  have sq : Y*Y = b*b := by
    rw [unit, Nat.add_mul, one_mul] at iden
    omega
  have yb : Y = b := by nlinarith
  rw [yb, mul_comm a b] at eq
  exact ⟨unit, Nat.eq_of_mul_eq_mul_left hb eq⟩

structure Step where
  a : ℕ
  b : ℕ
  n : ℕ
  top : ℕ

def valid (D Q l : ℕ) (s : Step) : Bool :=
  decide (0 < D ∧ 0 < s.b ∧ Nat.gcd s.b s.a = 1 ∧
    D*s.b*s.b ≤ s.a*s.a + s.n ∧ s.a*s.a ≤ D*s.b*s.b + s.n ∧
    2*s.n*s.top < s.b*D ∧ 2*s.b ≤ l ∧ l < s.top ∧
    (s.a*s.a ≠ D*s.b*s.b+1 ∨ s.a ≤ l ∨ s.top < s.a ∨
      s.a % 2 ≠ 1 ∨ ¬ (s.a*s.a-1 ∣ Q)))

def covers (D Q H : ℕ) : ℕ → List Step → Bool
  | l, [] => decide (H ≤ l)
  | l, s::ss => valid D Q l s && covers D Q H s.top ss

theorem covers_sound {D Q H X Y : ℕ} (pell : X*X = D*Y*Y+1)
    (odd : X % 2 = 1) (smooth : X*X-1 ∣ Q) (high : X ≤ H)
    (l : ℕ) (ss : List Step) (ok : covers D Q H l ss = true) (low : l < X) : False := by
  induction ss generalizing l with
  | nil =>
    simp only [covers, decide_eq_true_eq] at ok
    omega
  | cons s ss ih =>
    simp only [covers, Bool.and_eq_true, valid, decide_eq_true_eq] at ok
    obtain ⟨⟨hd,hb,hg,hlo,hhi,he,hl,_,hx⟩,rest⟩ := ok
    by_cases ht : X ≤ s.top
    · obtain ⟨hu,hx'⟩ := band_forces hd hb (show Nat.Coprime s.b s.a from hg)
        hlo hhi he (hl.trans_lt low) ht pell
      subst X
      rcases hx with h|h|h|h|h
      · exact h hu
      · omega
      · omega
      · exact h odd
      · exact h smooth
    · exact ih s.top rest (by omega)

def batch (Q H l : ℕ) (rs : List (ℕ × List Step)) : Bool :=
  rs.all (fun r => covers r.1 Q H l r.2)

theorem batch_sound {Q H l : ℕ} {rs : List (ℕ × List Step)}
    (ok : batch Q H l rs = true) {r : ℕ × List Step} (mem : r ∈ rs)
    {X Y : ℕ} (pell : X*X = r.1*Y*Y+1) (odd : X % 2 = 1)
    (smooth : X*X-1 ∣ Q) (high : X ≤ H) (low : l < X) : False :=
  covers_sound pell odd smooth high l r.2 (List.all_eq_true.mp ok r mem) low

#print axioms batch_sound

/-- A Farey bracket in the denominator variable. The strict upper case
forces Y ≥ q+b. Equality with the upper fraction forces the actual point. -/
theorem farey_forces {D p q a b X Y : ℕ}
    (hq : 0 < q) (hb : 0 < b) (det : a*q = p*b + 1)
    (lower : p*p < D*q*q) (upper : D*b*b < a*a)
    (hy : b ≤ Y) (lim : Y < q+b)
    (pell : X*X = D*Y*Y+1) : X = a ∧ Y = b := by
  have yp := hb.trans_le hy
  have small : p*Y < q*X := by
    by_contra hn
    have le := Nat.le_of_not_gt hn
    nlinarith only [Nat.mul_le_mul le le,
      Nat.mul_lt_mul_of_pos_right lower (Nat.mul_pos yp yp),
      congrArg (fun z => q*q*z) pell, Nat.zero_le (q*q)]
  have aux : b*X*b*X + Y*Y ≤ a*Y*a*Y + b*b := by
    nlinarith only [Nat.mul_le_mul_right (Y*Y) (Nat.succ_le_of_lt upper),
      congrArg (fun z => b*b*z) pell]
  have big : a*Y ≤ b*X := by
    by_contra hn
    have h1 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hn)
    have h2 := Nat.succ_le_of_lt small
    nlinarith only [Nat.mul_le_mul_right q h1, Nat.mul_le_mul_right b h2,
      congrArg (fun z => z*Y) det, lim]
  have yb : Y = b := by
    have sq : Y*Y ≤ b*b := by nlinarith only [aux, Nat.mul_le_mul big big]
    nlinarith
  refine ⟨?_, yb⟩
  subst Y
  have eq : a*b = b*X := by
    have sq : (b*X)*(b*X) ≤ (a*b)*(a*b) := by nlinarith only [aux]
    apply le_antisymm big
    by_contra hn
    have hs := Nat.succ_le_of_lt (Nat.lt_of_not_ge hn)
    nlinarith only [sq, Nat.mul_le_mul hs hs, Nat.zero_le (a*b)]
  exact Nat.eq_of_mul_eq_mul_left hb (by rw [← eq, mul_comm a b])

structure Bracket where
  p : ℕ
  q : ℕ
  a : ℕ
  b : ℕ

def bracketOK (D Q l H y : ℕ) (s : Bracket) : Bool :=
  decide (0 < s.q ∧ 0 < s.b ∧ s.a*s.q = s.p*s.b + 1 ∧
    s.p*s.p < D*s.q*s.q ∧ D*s.b*s.b < s.a*s.a ∧
    s.b ≤ y ∧ y < s.q+s.b ∧
    (s.a*s.a ≠ D*s.b*s.b+1 ∨ s.a ≤ l ∨ H < s.a ∨
      s.a % 2 ≠ 1 ∨ ¬ (s.a*s.a-1 ∣ Q)))

def brackets (D Q l H : ℕ) : ℕ → List Bracket → Bool
  | y, [] => decide (H < y)
  | y, s::ss => bracketOK D Q l H y s && brackets D Q l H (s.q+s.b) ss

theorem brackets_sound {D Q l H X Y : ℕ} (pell : X*X = D*Y*Y+1)
    (odd : X % 2 = 1) (smooth : X*X-1 ∣ Q) (low : l < X) (high : X ≤ H)
    (yh : Y ≤ H) (y : ℕ) (ss : List Bracket)
    (ok : brackets D Q l H y ss = true) (yl : y ≤ Y) : False := by
  induction ss generalizing y with
  | nil =>
    simp only [brackets, decide_eq_true_eq] at ok
    omega
  | cons s ss ih =>
    simp only [brackets, Bool.and_eq_true, bracketOK, decide_eq_true_eq] at ok
    obtain ⟨⟨hq,hb,det,hl,hu,hb',_,hx⟩,rest⟩ := ok
    by_cases ht : Y < s.q+s.b
    · obtain ⟨hx',hy'⟩ := farey_forces hq hb det hl hu (hb'.trans yl) ht pell
      subst X
      subst Y
      rcases hx with h|h|h|h|h
      · exact h pell
      · omega
      · omega
      · exact h odd
      · exact h smooth
    · exact ih _ rest (by omega)

#print axioms brackets_sound


/-- The positive primorial roots. -/
def wallRoots (r : ℕ) : Set ℕ := {a | Root r a}

/-- Cutoffs after which no consecutive smooth pair starts. -/
def wallCutoffs (r : ℕ) : Set ℕ :=
  {b | ∀ k : ℕ, b < k → ¬ Smooth r k}

noncomputable def A118478 (r : ℕ) : ℕ := sInf (wallRoots r)

/-- Use only with a nonempty cutoff set. The graph theorem below
    includes an IsLeast certificate so the empty-set default cannot pass. -/
noncomputable def A002072 (r : ℕ) : ℕ := sInf (wallCutoffs r)

theorem wallRoots_nonempty (r : ℕ) : (wallRoots r).Nonempty := by
  refine ⟨P r, ?_⟩
  change Root r (P r)
  refine ⟨?_, dvd_mul_right _ _⟩
  unfold P
  exact Finset.prod_pos (fun i _ => (Nat.prime_nth_prime i).pos)

theorem least_wallRoot (r : ℕ) : IsLeast (wallRoots r) (A118478 r) := by
  exact ⟨Nat.sInf_mem (wallRoots_nonempty r), fun _ ha => Nat.sInf_le ha⟩

theorem least_wallCutoff (r : ℕ) (h : (wallCutoffs r).Nonempty) :
    IsLeast (wallCutoffs r) (A002072 r) := by
  exact ⟨Nat.sInf_mem h, fun _ hb => Nat.sInf_le hb⟩

/-- The Wall itself supplies a cutoff, even without invoking Størmer. -/
theorem wallAt_iff_least_comparison (r : ℕ) :
    WallAt r ↔ IsLeast (wallCutoffs r) (A002072 r) ∧ A002072 r < A118478 r := by
  have hr := least_wallRoot r
  have root : Root r (A118478 r) := hr.1
  constructor
  · intro w
    have cut : A118478 r - 1 ∈ wallCutoffs r := by
      intro k hk hs
      have hlt := w k (A118478 r) hs root
      omega
    have hc := least_wallCutoff r ⟨_, cut⟩
    have hle : A002072 r ≤ A118478 r - 1 := hc.2 cut
    have hp : 0 < A118478 r := root.1
    exact ⟨hc, by omega⟩
  · rintro ⟨hc, hlt⟩ m a hm ha
    have bound : ∀ k : ℕ, A002072 r < k → ¬ Smooth r k := hc.1
    have hle : m ≤ A002072 r := Nat.le_of_not_gt (fun h => bound m h hm)
    have ha' : A118478 r ≤ a := hr.2 ha
    exact lt_of_le_of_lt hle (lt_of_lt_of_le hlt ha')

theorem wallAt_iff_oeis_comparison (r : ℕ) (h : (wallCutoffs r).Nonempty) :
    WallAt r ↔ A118478 r > A002072 r := by
  rw [wallAt_iff_least_comparison]
  exact ⟨fun hc => hc.2, fun hlt => ⟨least_wallCutoff r h, hlt⟩⟩

theorem oeis_extrema_of_blocks (h : ∀ n : ℕ, 30 ≤ n → n < A402105 n)
    (blocks : BlockInputs) (cert : R13) :
    (∀ r : ℕ, 14 ≤ r →
      IsLeast (wallCutoffs r) (A002072 r) ∧ A118478 r > A002072 r) ∧
    starts = catalogue := by
  obtain ⟨hw, he⟩ := oeis_of_blocks h blocks cert
  exact ⟨fun r hr => (wallAt_iff_least_comparison r).mp (hw r hr), he⟩

end R13Wall
