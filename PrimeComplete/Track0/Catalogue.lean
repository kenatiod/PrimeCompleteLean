import PrimeComplete.Track0.Support

/-!
# Finite catalogue and conditional classifications

The catalogue certificate is kept separate from the terminal bound.
The executable check factors n and n+1 separately, not their product.
-/
namespace PrimeComplete.Track0

def pairStarts : Finset ℕ :=
  {1,2,3,5,8,9,14,15,20,24,35,80,125,224,384,440,539,714,
    1715,2079,2400,3024,4374,9800,12375,123200,194480,633555}

def tripleStarts : Finset ℕ := {1,2,3,4,5,8,14,20,48,54,98,350,440}
def quadrupleStarts : Finset ℕ := {1,2,3,4,5,7,63}

def pairSupport (n : ℕ) : Finset ℕ := n.primeFactors ∪ (n+1).primeFactors

def supportCheckCore (s : Finset ℕ) : Bool :=
  decide (2 ≤ s.sup id ∧
    s = (Finset.range (s.sup id + 1)).filter Nat.Prime)

theorem supportCheckCore_spec {s : Finset ℕ} {N : ℕ}
    (hs : ∀ p : ℕ, p ∈ s ↔ p.Prime ∧ p ∣ N) :
    supportCheckCore s = true ↔ PC N := by
  simp only [supportCheckCore, decide_eq_true_eq]
  constructor
  · rintro ⟨hb, he⟩
    refine ⟨s.sup id, hb, ?_⟩
    intro p hp
    have hm : p ∈ s ↔ p ≤ s.sup id := by
      calc
        p ∈ s ↔ p ∈ (Finset.range (s.sup id + 1)).filter Nat.Prime :=
          Iff.of_eq (congrArg (fun t : Finset ℕ => p ∈ t) he)
        _ ↔ p ≤ s.sup id := by simp [hp]
    exact ⟨fun hd => hm.mp ((hs p).mpr ⟨hp,hd⟩),
      fun h => ((hs p).mp (hm.mpr h)).2⟩
  · rintro ⟨b, hb, h⟩
    have hle : s.sup id ≤ b := by
      apply Finset.sup_le
      intro p hp
      obtain ⟨hprime, hd⟩ := (hs p).mp hp
      exact (h p hprime).mp hd
    have htwo : 2 ∈ s := (hs 2).mpr ⟨by decide, (h 2 (by decide)).mpr hb⟩
    refine ⟨Finset.le_sup (f := id) htwo, ?_⟩
    ext p
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hp
      exact ⟨Nat.lt_succ_of_le (show p ≤ s.sup id from Finset.le_sup (f := id) hp), ((hs p).mp hp).1⟩
    · rintro ⟨hp, hprime⟩
      exact (hs p).mpr ⟨hprime, (h p hprime).mpr (by omega)⟩

/-- Cheap necessary test before constructing all primes through the
ceiling. This prevents very large intermediate prime ranges in the audit. -/
def smallPrimes : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,41}

def supportCheck (s : Finset ℕ) : Bool :=
  if ∀ p ∈ smallPrimes, p ≤ s.sup id → p ∈ s
  then supportCheckCore s else false

theorem supportCheck_spec {s : Finset ℕ} {N : ℕ}
    (hs : ∀ p : ℕ, p ∈ s ↔ p.Prime ∧ p ∣ N) :
    supportCheck s = true ↔ PC N := by
  have smallPrime : ∀ p ∈ smallPrimes, Nat.Prime p := by decide
  have necessary : PC N → ∀ p ∈ smallPrimes, p ≤ s.sup id → p ∈ s := by
    rintro ⟨b,hb,h⟩ p hp hle
    have hsup : s.sup id ≤ b := by
      apply Finset.sup_le
      intro j hj
      obtain ⟨hprime,hd⟩ := (hs j).mp hj
      exact (h j hprime).mp hd
    have hprime := smallPrime p hp
    exact (hs p).mpr ⟨hprime,(h p hprime).mpr (le_trans hle hsup)⟩
  unfold supportCheck
  split
  · exact supportCheckCore_spec hs
  · rename_i h
    constructor
    · intro hfalse
      contradiction
    · intro hpc
      exact False.elim (h (necessary hpc))

theorem pairSupport_spec {n p : ℕ} (hn : 0 < n) :
    p ∈ pairSupport n ↔ p.Prime ∧ p ∣ n * (n+1) := by
  simp only [pairSupport, Finset.mem_union, Nat.mem_primeFactors_of_ne_zero (show n ≠ 0 by omega),
    Nat.mem_primeFactors_of_ne_zero (show n+1 ≠ 0 by omega)]
  constructor
  · rintro (⟨hp, hd⟩ | ⟨hp, hd⟩)
    · exact ⟨hp, (hp.dvd_mul).mpr (Or.inl hd)⟩
    · exact ⟨hp, (hp.dvd_mul).mpr (Or.inr hd)⟩
  · rintro ⟨hp, hd⟩
    rcases (hp.dvd_mul).mp hd with hd | hd
    · exact Or.inl ⟨hp,hd⟩
    · exact Or.inr ⟨hp,hd⟩

def pairCheck (n : ℕ) : Bool := supportCheck (pairSupport n)

theorem pairCheck_spec {n : ℕ} (hn : 0 < n) :
    pairCheck n = true ↔ Brocard.PairPrimeComplete n :=
  supportCheck_spec (fun _ => pairSupport_spec hn)

/-- Exact finite statement, not a tail assumption. -/
def PairCatalogueCertificate : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 633555 →
    (Brocard.PairPrimeComplete n ↔ n ∈ pairStarts)

theorem catalogue_of_check
    (h : ∀ n : Fin 633556, 0 < n.val →
      (pairCheck n.val = true ↔ n.val ∈ pairStarts)) :
    PairCatalogueCertificate := by
  intro n hn hb
  exact (pairCheck_spec hn).symm.trans (h ⟨n, by omega⟩ hn)

theorem pair_classification (terminal : Brocard.TerminalPairBound)
    (cert : PairCatalogueCertificate) {n : ℕ} (hn : 0 < n) :
    Brocard.PairPrimeComplete n ↔ n ∈ pairStarts := by
  constructor
  · intro h
    have hb : n ≤ 633555 := by
      by_contra hnot
      exact terminal n (by omega) h
    exact (cert n hn hb).mp h
  · intro h
    have hb : n ≤ 633555 := by
      have hm : ∀ m ∈ pairStarts, m ≤ 633555 := by decide
      exact hm n h
    exact (cert n hn hb).mpr h

/- Native finite computation, separate from the unproved terminal bound.
This uses Lean's compiled decision procedure; it is not a kernel-only
certificate. Audit its axioms and runtime separately. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem finite_pair_catalogue : PairCatalogueCertificate := by
  have h : ∀ i : Fin 634, ∀ j : Fin 1000,
      let n := 1000*i.val+j.val
      0 < n → n ≤ 633555 → (pairCheck n = true ↔ n ∈ pairStarts) := by
    native_decide
  intro n hn hb
  let i : Fin 634 := ⟨n/1000, by omega⟩
  let j : Fin 1000 := ⟨n%1000, by omega⟩
  have he : 1000*i.val+j.val = n := by
    dsimp [i,j]
    omega
  have hc := h i j
  dsimp only at hc
  rw [he] at hc
  exact (pairCheck_spec hn).symm.trans (hc hn hb)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem triple_filter :
    ∀ n : Fin 795, (W n.val ∈ pairStarts ↔ n.val ∈ tripleStarts) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem quadruple_filter :
    ∀ n : Fin 1125, (V n.val ∈ pairStarts ↔ n.val ∈ quadrupleStarts) := by decide +kernel

theorem triple_classification (terminal : Brocard.TerminalPairBound)
    (cert : PairCatalogueCertificate) {n : ℕ} (hn : 0 < n) :
    PC (block n 3) ↔ n ∈ tripleStarts := by
  have hw : 0 < W n := by unfold W; positivity
  constructor
  · intro h
    have hb := m3_bound terminal h
    have hm := (pair_classification terminal cert hw).mp ((m3_map n).mp h)
    exact (triple_filter ⟨n, by omega⟩).mp hm
  · intro h
    have hb : n < 795 := (show ∀ m ∈ tripleStarts, m < 795 by decide) n h
    have hm := (triple_filter ⟨n, hb⟩).mpr h
    exact (m3_map n).mpr ((pair_classification terminal cert hw).mpr hm)

theorem quadruple_classification (terminal : Brocard.TerminalPairBound)
    (cert : PairCatalogueCertificate) {n : ℕ} (hn : 0 < n) :
    PC (block n 4) ↔ n ∈ quadrupleStarts := by
  have hv : 0 < V n := by
    have h := two_mul_V n
    have hp : 0 < n * (n+3) := by positivity
    omega
  constructor
  · intro h
    have hb := m4_bound terminal h
    have hm := (pair_classification terminal cert hv).mp ((m4_map n).mp h)
    exact (quadruple_filter ⟨n, by omega⟩).mp hm
  · intro h
    have hb : n < 1125 := (show ∀ m ∈ quadrupleStarts, m < 1125 by decide) n h
    have hm := (quadruple_filter ⟨n, hb⟩).mpr h
    exact (m4_map n).mpr ((pair_classification terminal cert hv).mpr hm)

theorem symmetric_classification (terminal : Brocard.TerminalPairBound)
    (cert : PairCatalogueCertificate) {n : ℕ} (hn : 1 < n) :
    PC ((n-1)*(n+1)) ↔ ∃ m ∈ pairStarts, n = 2*m+1 := by
  constructor
  · intro h
    obtain ⟨m, hm, hp⟩ := symmetric_to_pair h
    exact ⟨m, (pair_classification terminal cert (by omega)).mp hp, hm⟩
  · rintro ⟨m, hm, rfl⟩
    have hpos : 0 < m := (show ∀ m ∈ pairStarts, 0 < m by decide) m hm
    exact (symmetric_odd_map m).mpr ((pair_classification terminal cert hpos).mpr hm)

end PrimeComplete.Track0
