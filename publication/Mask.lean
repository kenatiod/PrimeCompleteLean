module
public import Solution
@[expose] public section
namespace R13Wall

/-- The first listed prime occupies the low bit. -/
def kernelAt : List ℕ → ℕ → ℕ
  | [], _ => 1
  | p :: ps, i => if i % 2 = 0 then kernelAt ps (i/2) else p * kernelAt ps (i/2)

theorem kernel_zero (ps : List ℕ) : kernelAt ps 0 = 1 := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simpa [kernelAt] using ih

/-- Divisor coverage does not require uniqueness or a cardinality assumption. -/
theorem mask_exists (ps : List ℕ) (hp : ∀ p ∈ ps, Nat.Prime p)
    (d : ℕ) (hd : d ∣ ps.prod) :
    ∃ i < 2^ps.length, kernelAt ps i = d := by
  induction ps generalizing d with
  | nil =>
    have h : d = 1 := Nat.dvd_one.mp (by simpa using hd)
    exact ⟨0, by simp, h.symm⟩
  | cons p ps ih =>
    have pp := hp p (by simp)
    have tail : ∀ q ∈ ps, Nat.Prime q := fun q hq => hp q (by simp [hq])
    rw [List.prod_cons] at hd
    rw [List.length_cons, pow_succ]
    by_cases he : p ∣ d
    · obtain ⟨e, rfl⟩ := he
      have hv : e ∣ ps.prod := by
        obtain ⟨t, ht⟩ := hd
        exact ⟨t, Nat.eq_of_mul_eq_mul_left pp.pos (by rw [ht, mul_assoc])⟩
      obtain ⟨i, hi, h⟩ := ih tail e hv
      refine ⟨2*i+1, by omega, ?_⟩
      rw [kernelAt, if_neg (show (2*i+1)%2 ≠ 0 by omega),
        show (2*i+1)/2 = i by omega, h]
    · have hc := (pp.coprime_iff_not_dvd.mpr he).symm
      obtain ⟨i, hi, h⟩ := ih tail d (hc.dvd_of_dvd_mul_left hd)
      refine ⟨2*i, by omega, ?_⟩
      rw [kernelAt, if_pos (show (2*i)%2 = 0 by omega),
        show (2*i)/2 = i by omega, h]

inductive Evidence where
  | band (ss : List Step)
  | farey (ss : List Bracket)

def checkRow (d Q l H : ℕ) : Evidence → Bool
  | .band ss => covers d Q H l ss
  | .farey ss => brackets d Q l H 1 ss

def scan (ps : List ℕ) (Q l H stop : ℕ) : ℕ → List Evidence → Bool
  | i, [] => decide (i = stop)
  | i, row :: rs => checkRow (kernelAt ps i) Q l H row && scan ps Q l H stop (i+1) rs

def Safe (d Q l H : ℕ) : Prop :=
  ∀ X Y : ℕ, X*X = d*Y*Y+1 → X%2 = 1 → X*X-1 ∣ Q →
    l < X → X ≤ H → 1 ≤ Y → Y ≤ H → False

def Region (ps : List ℕ) (Q l H start stop : ℕ) : Prop :=
  ∀ i, start ≤ i → i < stop → Safe (kernelAt ps i) Q l H

theorem scan_sound {ps : List ℕ} {Q l H stop start : ℕ} (rs : List Evidence)
    (ok : scan ps Q l H stop start rs = true) : Region ps Q l H start stop := by
  induction rs generalizing start with
  | nil =>
    simp only [scan, decide_eq_true_eq] at ok
    intro i hi hj
    omega
  | cons r rs ih =>
    simp only [scan, Bool.and_eq_true] at ok
    intro i hi hj
    by_cases he : start = i
    · subst i
      intro X Y pell odd sm lo high yl yh
      cases r with
      | band ss => exact covers_sound pell odd sm high l ss ok.1 lo
      | farey ss => exact brackets_sound pell odd sm lo high yh 1 ss ok.1 yl
    · exact ih (start := start+1) ok.2 i (by omega) hj

theorem joinRegions {ps : List ℕ} {Q l H a b c : ℕ}
    (x : Region ps Q l H a b) (y : Region ps Q l H b c) :
    Region ps Q l H a c := by
  intro i hi hj
  by_cases h : i < b
  · exact x i hi h
  · exact y i (by omega) hj

theorem divisor_safe {ps : List ℕ} {Q l H : ℕ}
    (hp : ∀ p ∈ ps, Nat.Prime p)
    (all : Region ps Q l H 1 (2^ps.length))
    {d : ℕ} (gt : 1 < d) (hd : d ∣ ps.prod) : Safe d Q l H := by
  obtain ⟨i, hi, he⟩ := mask_exists ps hp d hd
  have hl : 1 ≤ i := by
    by_contra hn
    rw [show i = 0 by omega, kernel_zero] at he
    omega
  rw [← he]
  exact all i hl hi

#print axioms divisor_safe
#print axioms scan_sound
end R13Wall
