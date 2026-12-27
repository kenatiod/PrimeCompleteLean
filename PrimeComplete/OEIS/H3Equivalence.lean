import PrimeComplete.OEIS.A402105
import PrimeComplete.External.LeftToSolveH3

/-!
# Three equivalent conjectures on consecutive smooth integers

The order-wise Pell bound is equivalent to the product bound at each
order r ≥ 30. The equivalence with A402105 is for the entire tail:
a counterexample at order r can occur in a later interval n ≥ r.
No finite catalogue or conjectural assumption enters the equivalences.
-/

namespace PrimeComplete.H3Equivalence

open OMA Pell

/-- The conjecture in OEIS A402105. -/
def IntervalBound : Prop := ∀ n : ℕ, 30 ≤ n → n < A402105 n

/-- The largest smooth pair has product below the corresponding primorial. -/
def ProductBound : Prop :=
  ∀ r : ℕ, 30 ≤ r → A002072 r * (A002072 r + 1) < primorial r

/-- Reconcile the two indexing conventions for the first r primes. -/
theorem primorial_eq (r : ℕ) : S_oeis_a141399.primorial r = primorial r := by
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have eq : primeSupport r = (Finset.range r).image (Nat.nth Nat.Prime) := by
    ext p
    rw [mem_primeSupport, Finset.mem_image]
    constructor
    · rintro ⟨lt,hp⟩
      refine ⟨Nat.count Nat.Prime p, Finset.mem_range.mpr ?_, Nat.nth_count hp⟩
      exact mono.lt_iff_lt.mp ((Nat.nth_count hp).trans_lt lt)
    · rintro ⟨i,hi,rfl⟩
      exact ⟨mono (Finset.mem_range.mp hi), Nat.prime_nth_prime i⟩
  unfold primorial S_oeis_a141399.primorial
  rw [eq, Finset.prod_image (fun _ _ _ _ h => mono.injective h)]

private theorem support_of_le {q r : ℕ} (hr : 0 < r) (hp : q.Prime)
    (h : q ≤ orderPrime r) : q ∈ primeSupport r :=
  mem_primeSupport.mpr ⟨lt_of_le_of_lt h
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime (show r-1 < r by omega)), hp⟩

private theorem smooth_of_gpf {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (h : _root_.Track1.greatestPrimeFactor (m*(m+1)) ≤ orderPrime r) :
    m ∈ smoothPairs r := by
  apply smoothPairs_iff.mpr
  intro q hq hd
  exact support_of_le hr hq ((_root_.Track1.le_greatestPrimeFactor
    (by positivity : m*(m+1) ≠ 0) hq hd).trans h)

private theorem index_spec {m : ℕ} (hm : 0 < m) :
    ∃ k : ℕ, 0 < k ∧ _root_.Track1.greatestPrimeFactor (m*(m+1)) = orderPrime k := by
  have hp := _root_.Track1.greatestPrimeFactor_prime (show 1 < m*(m+1) by nlinarith)
  exact ⟨Nat.count Nat.Prime _ + 1, Nat.succ_pos _, (Nat.nth_count hp).symm⟩

/-- Avoid the empty-set convention for the natural-number infimum. -/
theorem interval_witness (n : ℕ) (hn : 30 ≤ n) :
    ∃ m : ℕ, primorial n ≤ m*(m+1) ∧ m*(m+1) < primorial (n+1) := by
  have hex : ∃ j : ℕ, primorial n ≤ j*(j+1) :=
    ⟨primorial n, by nlinarith⟩
  let m := Nat.find hex
  have lo : primorial n ≤ m*(m+1) := Nat.find_spec hex
  have hp := primorial_order_pos n
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; rw [h] at lo; simp at lo; omega)
  have prev := Nat.find_min hex (show m-1 < m by omega)
  rw [Nat.sub_add_cancel hm] at prev
  have aux : m*m < primorial n + m := by
    have h := congrArg (fun t : ℕ => t*m) (Nat.sub_add_cancel hm)
    dsimp at h
    nlinarith
  have step : primorial (n+1) = primorial n * Nat.nth Nat.Prime n := by
    rw [← primorial_eq, ← primorial_eq]
    exact Finset.prod_range_succ _ _
  refine ⟨m, lo, ?_⟩
  rw [step]
  have hprime := Nat.add_two_le_nth_prime n
  have hle : 4 * primorial n ≤ primorial n * Nat.nth Nat.Prime n := by
    rw [mul_comm 4]
    exact Nat.mul_le_mul_left _ (by omega)
  have hmp : m ≤ primorial n := Nat.find_min' hex (by nlinarith)
  nlinarith

private def indices (n : ℕ) : Set ℕ :=
  {k | 0 < k ∧ ∃ m : ℕ, primorial n ≤ m*(m+1) ∧ m*(m+1) < primorial (n+1) ∧
    _root_.Track1.greatestPrimeFactor (m*(m+1)) = orderPrime k}

theorem product_iff_interval : ProductBound ↔ IntervalBound := by
  constructor
  · intro bound n hn
    obtain ⟨w,lo,hi⟩ := interval_witness n hn
    have pos := primorial_order_pos n
    have hw : 0 < w := by by_contra! h; have : w = 0 := by omega; simp [this] at lo; omega
    obtain ⟨k,hk,he⟩ := index_spec hw
    have ne : (indices n).Nonempty := ⟨k,hk,w,lo,hi,he⟩
    have mem : A402105 n ∈ indices n := Nat.sInf_mem ne
    obtain ⟨_,m,ml,_,e⟩ := mem
    by_contra! small
    have hm : 0 < m := by by_contra! h; have : m = 0 := by omega; simp [this] at ml; omega
    have hs := smooth_of_gpf hm (show 0 < n by omega) (e.le.trans (orderPrime_mono small))
    have hle := le_A002072_of_smooth hs
    exact (not_lt_of_ge (ml.trans (Nat.mul_le_mul hle (Nat.succ_le_succ hle)))) (bound n hn)
  · intro bound r hr
    by_contra! large
    have hs := A002072_is_smooth (show 0 < r by omega)
    have hm := smoothPairs_pos hs
    obtain ⟨n,lo,hi⟩ := exists_primorial_interval (Nat.mul_pos hm (Nat.succ_pos _))
    have hrn : r ≤ n := by
      by_contra! h
      exact (not_lt_of_ge ((primorial_le_of_le (show n+1 ≤ r by omega)).trans large)) hi
    obtain ⟨k,hk,e⟩ := index_spec hm
    have hmin : A402105 n ≤ k := Nat.sInf_le (s := indices n) ⟨hk,_,lo,hi,e⟩
    have le := e.ge.trans (smooth_gpf_le_orderPrime hs)
    have lt := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).le_iff_le.mp le
    have := bound n (hr.trans hrn)
    omega

/-- One order of the original Pell hypothesis. -/
def PellBoundAt (r : ℕ) : Prop :=
  ∀ D : ℕ, D ∣ 6*(S_oeis_a141399.primorial r)^2 →
    ∀ u : Solution₁ (D : ℤ), IsFundamental u → Odd u.x →
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ u.y → (p : ℤ) ∣ D) →
      u.x^2 < 4*(S_oeis_a141399.primorial r : ℤ)+1

private theorem support_of_coefficient {r q D : ℕ} (hr : 30 ≤ r)
    (hd : D ∣ 6*(S_oeis_a141399.primorial r)^2) (hq : q.Prime) (h : q ∣ D) :
    q ∈ primeSupport r := by
  rw [primorial_eq] at hd
  rcases hq.dvd_mul.mp (h.trans hd) with six | sq
  · exact mem_primeSupport.mpr ⟨lt_of_le_of_lt (Nat.le_of_dvd (by decide : 0 < 6) six)
      (by have := Nat.add_two_le_nth_prime r; omega), hq⟩
  · have hp : q ∣ primorial r := hq.dvd_of_dvd_pow sq
    unfold primorial at hp
    obtain ⟨p,hp,d⟩ := (hq.prime.dvd_finsetProd_iff (fun i : ℕ => i)).mp hp
    have e : q = p := (Nat.dvd_prime_two_le (mem_primeSupport.mp hp).2 hq.two_le).mp d
    exact e.symm ▸ hp

/-- The descent produces a fundamental unit for the maximal pair.
Conversely every unit under the support conditions produces a smooth pair. -/
theorem pell_iff_product_at {r : ℕ} (hr : 30 ≤ r) :
    PellBoundAt r ↔ A002072 r * (A002072 r + 1) < primorial r := by
  have pos : 0 < r := by omega
  constructor
  · intro h
    let m := A002072 r
    have hs : m ∈ smoothPairs r := A002072_is_smooth pos
    have hm := smoothPairs_pos hs
    have le (p : ℕ) (hp : p.Prime) (d : p ∣ m*(m+1)) : p ≤ orderPrime r :=
      (_root_.Track1.le_greatestPrimeFactor (by positivity : m*(m+1) ≠ 0) hp d).trans
        (smooth_gpf_le_orderPrime hs)
    obtain ⟨D,hd,u,hu,supp,hx⟩ := R_oeis_a141399_R1.extract pos hm
      (fun p hp d => le p hp (dvd_mul_of_dvd_left d _))
      (fun p hp d => le p hp (dvd_mul_of_dvd_right d _))
    have odd : Odd u.x := ⟨m,hx⟩
    have bound := h D hd u hu odd supp
    rw [hx, primorial_eq] at bound
    have lt : (m:ℤ)*(m+1) < (primorial r:ℤ) := by nlinarith
    exact_mod_cast lt
  · intro h D hd u hu odd supp
    obtain ⟨z,hz⟩ := odd
    have hx := hu.1
    let m := z.toNat
    have eq : u.x = 2*(m:ℤ)+1 := by unfold m; omega
    have ident : (4:ℤ) * ((m:ℤ)*(m+1)) = (D:ℤ)*u.y^2 := by
      have e := u.prop
      rw [eq] at e
      nlinarith
    have smooth : m ∈ smoothPairs r := by
      apply smoothPairs_iff.mpr
      intro q hq d
      apply support_of_coefficient hr hd hq
      have d' : (q:ℤ) ∣ (m:ℤ)*(m+1) := by exact_mod_cast d
      have div : (q:ℤ) ∣ (D:ℤ)*u.y^2 := ident ▸ dvd_mul_of_dvd_right d' 4
      have prime := Nat.prime_iff_prime_int.mp hq
      have cast : (q:ℤ) ∣ (D:ℤ) := by
        rcases prime.dvd_or_dvd div with a | b
        · exact a
        · exact supp q hq (prime.dvd_of_dvd_pow b)
      exact_mod_cast cast
    have le := le_A002072_of_smooth smooth
    have lt := lt_of_le_of_lt (Nat.mul_le_mul le (Nat.succ_le_succ le)) h
    have cast : (m:ℤ)*(m+1) < (primorial r:ℤ) := by exact_mod_cast lt
    rw [eq, primorial_eq]
    nlinarith

/-- Left to Solve R1.H3 is precisely the A002072 product bound. -/
theorem H3_iff_product : R_oeis_a141399_R1.H3 ↔ ProductBound :=
  ⟨fun h r hr => (pell_iff_product_at hr).mp (h r hr),
   fun h r hr => (pell_iff_product_at hr).mpr (h r hr)⟩

/-- The three formulations, with their quantifiers and thresholds explicit. -/
theorem three_way_equivalence :
    (R_oeis_a141399_R1.H3 ↔
      ∀ r : ℕ, 30 ≤ r → A002072 r * (A002072 r + 1) < primorial r) ∧
    ((∀ r : ℕ, 30 ≤ r → A002072 r * (A002072 r + 1) < primorial r) ↔
      ∀ n : ℕ, 30 ≤ n → n < A402105 n) ∧
    (R_oeis_a141399_R1.H3 ↔ ∀ n : ℕ, 30 ≤ n → n < A402105 n) :=
  ⟨H3_iff_product, product_iff_interval, H3_iff_product.trans product_iff_interval⟩

#print axioms three_way_equivalence

end PrimeComplete.H3Equivalence
