import PrimeComplete.MaskCoverage
import PrimeComplete.Track0.A403173

/-!
# A403173 through order 13

The order belongs to the entire product. Its first two terms may omit
primes. For their reduced Størmer parameter d, let M multiply the missing
primes and T multiply the primes of reduced exponent two. The full row
has d M² = D Q² and Q = T M. Thus y divides M times the row cap,
and T y divides Q times the cap. Checking only divisors of the original
cap would lose solutions.

Run python3 scripts/a403173_r13.py ../LC_Solver/Certificates_v7 and
lake build +PrimeComplete.A403173Data.All to instantiate the coverage
hypothesis below. The generated finite checks use native_decide.
-/

namespace PrimeComplete.Track0.R13
open Nat.Stormer PrimeComplete.PellCertificate PrimeComplete.PellCertificate.Compact

def P : ℕ := 304250263527210

theorem primorial_eq : primorial 13 = P := by
  unfold primorial
  rw [← smallSupport_eq (show 13 ≤ 18 by decide)]
  decide +kernel

def Smooth (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p ≤ 41

-- Exhausting the fuel accepts the candidate. Only rejection matters.
def test : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, n => if n = 1 then true else
      if n.gcd P = 1 then false else test k (n / n.gcd P)

theorem passes (k n : ℕ) (hs : Smooth n) : test k n = true := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [test]
    split
    · rfl
    rename_i hn
    split
    · rename_i hg
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
      have h : ∀ i : Fin 42, i.val.Prime → i.val ∣ P := by decide +kernel
      have hpP : p ∣ P := h ⟨p, by have := hs p hp hd; omega⟩ hp
      exact (hp.ne_one (Nat.dvd_one.mp (hg ▸ Nat.dvd_gcd hd hpP))).elim
    · apply ih
      exact fun p hp hd => hs p hp (dvd_trans hd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n P)))

def tailOK (n : ℕ) : Bool :=
  test 64 (n+2) && test 64 (n+3) && test 64 (n+4)

def checkT (D t : ℕ) : Bool :=
  let a := 1+D*t^2
  let x := Nat.sqrt a
  x^2 != a || x % 2 == 0 || decide (x / 2 ≤ 1517) || !tailOK (x/2)

def Valid (r : CompactRow) : Prop :=
  PositiveUnit r.D (r.x,r.y) ∧ 0 < r.Q ∧ 0 < r.cap ∧
  r.c < r.d ∧ Nat.Coprime r.d r.c ∧
  (modPower r.D (r.Q*r.cap*r.d) (r.x,r.y) r.bits).2 = r.Q*r.cap*r.c ∧
  r.D*r.Q = P ∧ FactorsValid r.factors ∧ factorProduct r.factors = r.Q*r.cap ∧
  (divisorCandidates r.factors).all (checkT r.D) = true

instance (r : CompactRow) : Decidable (Valid r) := by
  unfold Valid
  infer_instance

def Bound (a : ℕ) : Prop :=
  ∀ n d y M T : ℕ, 0 < n → 0 < y → (2*n+1)^2 = 1+d*y^2 →
    (∀ p : ℕ, p.Prime → p ∣ y → p ∣ d) →
    d*M^2 = a → a = P*(T*M) → tailOK n = true → n ≤ 1517

theorem sound {r : CompactRow} (h : Valid r) : Bound r.d := by
  obtain ⟨hb,hQ,hB,hc,hcop,hres,hP,hfac,hprod,hcheck⟩ := h
  intro n d y M T hn hy hxy hs he ha ht
  have hq : r.Q = T*M := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < P by decide)
    calc
      P*r.Q = r.D*r.Q^2 := by rw [← hP]; ring
      _ = P*(T*M) := ha
  have hm : 0 < M := by
    by_contra! h0
    rw [show M = 0 by omega, mul_zero] at hq
    omega
  have hd : d = r.D*T^2 := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < M^2 by positivity)
    rw [he, CompactRow.d, hq]
    ring
  obtain ⟨X,Y,C,hX,hY,hXY,hBC,hco⟩ :=
    witness_of_modular_cap r.bits hb hQ hB hc hcop hres
  change X^2 = 1+r.d*Y^2 at hXY
  rw [← he] at hXY
  have hXY' : X^2 = 1+d*(M*Y)^2 := by rw [hXY]; ring
  have hc' : Nat.Coprime d C :=
    Nat.Coprime.of_dvd_left (show d ∣ r.d from by rw [← he]; exact dvd_mul_right _ _) hco
  have hv : y ∣ M*r.cap :=
    smoothPell_y_dvd_cap (by omega) hy hxy hs hX (Nat.mul_pos hm hY) hXY'
      (by rw [hBC, mul_assoc]) hc'
  have hv' : T*y ∣ factorProduct r.factors := by
    rw [hprod, hq, mul_assoc]
    exact Nat.mul_dvd_mul_left T hv
  have hcand := List.all_eq_true.mp hcheck _ (divisor_mem_candidates hfac hv')
  have heq : 1+r.D*(T*y)^2 = (2*n+1)^2 := by rw [hxy, hd]; ring
  unfold checkT at hcand
  simp only [heq, Nat.sqrt_eq', show (2*n+1)/2 = n by omega,
    show (2*n+1)%2 = 1 by omega, ht] at hcand
  simpa using hcand

def Covers (lo hi : ℕ) : Prop :=
  ∀ i : ℕ, lo ≤ i → i < hi → Bound (maskParameter (maskPrimes 13) i)

theorem join {l m h : ℕ} (a : Covers l m) (b : Covers m h) : Covers l h := by
  intro i hi hj
  by_cases e : i < m
  · exact a i hi e
  · exact b i (by omega) hj

theorem chunk {lo hi : ℕ} (rs : List CompactRow)
    (hv : ∀ r ∈ rs, Valid r)
    (he : (List.range (hi-lo)).map (fun j => maskParameter (maskPrimes 13) (lo+j)) =
      rs.map CompactRow.d) : Covers lo hi := by
  intro i hi hj
  have hm : maskParameter (maskPrimes 13) i ∈ rs.map CompactRow.d := by
    rw [← he]
    apply List.mem_map.mpr
    refine ⟨i-lo,List.mem_range.mpr (by omega),?_⟩
    rw [show lo+(i-lo) = i by omega]
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp hm
  rw [← eq]
  exact sound (hv r hr)

theorem start_bound (cov : Covers 1 8192) {n : ℕ}
    (h : n ∈ smoothPairs 13) (ht : tailOK n = true) : n ≤ 1517 := by
  classical
  let s := primeSupport 13
  let z := consecutivePellNumber n
  let e := fun p : ℕ => reducedExponent (z.factorization p)
  let O := s.filter (fun p => e p = 1)
  let M := ∏ p ∈ s, if e p = 0 then p else 1
  let T := ∏ p ∈ s, if e p = 2 then p else 1
  let d := pellParameter s z
  let y := pellSquareFactor s z
  let a := parameterFor s O
  have h2 := two_mem_primeSupport (show 0 < 13 by decide)
  have ho : O.Nonempty := by
    obtain ⟨p,hp⟩ := consecutiveCode_admissible h2 h.1 h.2
    exact ⟨p.val,Finset.mem_filter.mpr ⟨p.property,congrArg Fin.val hp⟩⟩
  have spec := maskPrimes_check ⟨13,by decide⟩
  have ha : a ∈ parameterSpace (maskPrimes 13).toFinset := by
    rw [spec.2.2, smallSupport_eq (by decide)]
    exact Finset.mem_image.mpr ⟨O, Finset.mem_erase.mpr
      ⟨ho.ne_empty,Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩, rfl⟩
  obtain ⟨i,hi,hj,he⟩ := parameterSpace_exists_mask _ spec.1 ha
  rw [spec.2.1] at hj
  have b := cov i hi hj
  rw [he] at b
  have hxy : (2*n+1)^2 = 1+d*y^2 := consecutive_pell_equation h2 h.1 h.2
  have hy : 0 < y := pellSquareFactor_pos_of_consecutive h2 h.1 h.2
  refine b n d y M T (smoothPairs_pos h) hy hxy
    (fun p hp hd => prime_dvd_pellParameter_of_dvd_pellSquareFactor hp hd) ?_ ?_ ht
  · change (∏ p ∈ s, p ^ e p) * (∏ p ∈ s, if e p = 0 then p else 1)^2 =
      parameterFor s O
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hl : e p < 3 := reducedExponent_lt_three _
    have cases_e : e p = 0 ∨ e p = 1 ∨ e p = 2 := by omega
    rcases cases_e with he0 | he0 | he0 <;> simp [O, hp, he0]
  · rw [← primorial_eq]
    change parameterFor s O = (∏ p ∈ s, p) * (T*M)
    unfold T M parameterFor
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hl : e p < 3 := reducedExponent_lt_three _
    have cases_e : e p = 0 ∨ e p = 1 ∨ e p = 2 := by omega
    rcases cases_e with he0 | he0 | he0 <;> simp [O, hp, he0,pow_two]

theorem small : ∀ i : Fin 1518, 2 ≤ i.val →
    test 64 i.val = true → test 64 (i.val+1) = true → tailOK i.val = true →
    ∃ j : Fin 64, (i.val+j.val).Prime ∧ i.val+j.val ≤ run i.val (i.val+j.val) 2 := by
  native_decide

theorem exclusion (cov : Covers 1 8192) {n x : ℕ}
    (hc : CompositeInterval n x) (hpc : PC (through n x))
    (hs : Smooth (through n x)) : x+1-n ≤ 4 := by
  by_contra hbad
  have hn := (hc n le_rfl (by omega)).1
  have each : ∀ m, n ≤ m → m ≤ x → Smooth m := by
    intro m hm hx p hp hd
    exact hs p hp ((prime_dvd_through_iff hp).mpr ⟨m,hm,hx,hd⟩)
  have pass : ∀ m, n ≤ m → m ≤ x → test 64 m = true :=
    fun m hm hx => passes _ _ (each m hm hx)
  have ht : tailOK n = true := by
    simp [tailOK,pass (n+2) (by omega) (by omega),
      pass (n+3) (by omega) (by omega),pass (n+4) (by omega) (by omega)]
  have hm : n ∈ smoothPairs 13 := by
    apply smoothPairs_iff.mpr
    intro p hp hd
    have hle : p ≤ 41 := by
      rcases hp.dvd_mul.mp hd with h1|h2
      · exact each n le_rfl (by omega) p hp h1
      · exact each (n+1) (by omega) (by omega) p hp h2
    rw [← smallSupport_eq (by decide)]
    exact Nat.mem_primesBelow.mpr ⟨show p < 43 by omega,hp⟩
  have hb := start_bound cov hm ht
  obtain ⟨j,hp,hj⟩ := small ⟨n,by omega⟩ hn (pass n le_rfl (by omega))
    (pass (n+1) (by omega) (by omega)) ht
  change (n+j.val).Prime at hp
  change n+j.val ≤ run n (n+j.val) 2 at hj
  have hx : x < n+j.val := by
    by_contra hle
    exact (hc _ (by omega) (by omega)).2 hp
  have := run_le_candidate (n := n) (q := n+j.val) (u := x)
    (by omega) ⟨by omega,hx,hpc⟩ 2
  omega

/-- Every gap index is allowed. Only the prime factors of the product
are restricted to the first thirteen primes. -/
theorem gap (cov : Covers 1 8192) {r n x : ℕ} (hr : 0 < r)
    (h : (n,x) ∈ gapBlocks (Nat.nth Nat.Prime (r-1)) (Nat.nth Nat.Prime r))
    (hs : Smooth (through n x)) : x+1-n ≤ 4 := by
  obtain ⟨hn,_,hx,hpc⟩ := mem_gapBlocks.mp h
  exact exclusion cov (interior_composite (Nat.nth_mem_of_infinite primes_infinite _)
    (indexed_gap_nextPrime hr) hn hx) hpc hs

end PrimeComplete.Track0.R13
