/-
Copyright (c) 2026 Ken Clements. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ken Clements (with ChatGPT; independent sieve approach suggested by Claude)
-/
import PrimeComplete.Core.Brocard

/-!
# Independent kernel-only finite prime-complete sieve

No Størmer or Pell dependency. A positive number below 2^fuel can
be stripped of a prime by at most fuel divisions. The scan accepts
exactly a nonempty initial prime support (for inputs greater than 1)
in the certified numerical range.
-/

namespace PrimeComplete.Track0.KernelSieve

def strip (p : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel+1, n => if p ∣ n then strip p fuel (n/p) else n

/-- Stripping preserves positivity and all other prime divisors. -/
theorem strip_spec (fuel : ℕ) {p n : ℕ} (hp : p.Prime)
    (hn : 0 < n) (hb : n < 2^fuel) :
    0 < strip p fuel n ∧ strip p fuel n ≤ n ∧
      ¬ p ∣ strip p fuel n ∧
      ∀ q : ℕ, q.Prime → q ≠ p →
        (q ∣ n ↔ q ∣ strip p fuel n) := by
  induction fuel generalizing n with
  | zero => simp at hb; omega
  | succ fuel ih =>
    by_cases hd : p ∣ n
    · have he : n / p * p = n := Nat.div_mul_cancel hd
      have hpos : 0 < n / p := by
        by_contra h
        have hz : n / p = 0 := Nat.eq_zero_of_not_pos h
        rw [hz, zero_mul] at he
        omega
      have hle : n / p * 2 ≤ n := by
        calc
          n / p * 2 ≤ n / p * p := Nat.mul_le_mul_left _ hp.two_le
          _ = n := he
      have hsmall : n / p < 2^fuel := by
        rw [pow_succ] at hb
        omega
      obtain ⟨h1,h2,h3,h4⟩ := ih hpos hsmall
      simp only [strip, if_pos hd]
      refine ⟨h1, h2.trans (by omega), h3, ?_⟩
      intro q hq hqp
      have hnp : ¬ q ∣ p := by
        intro h
        exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
      have hdiv : q ∣ n ↔ q ∣ n / p := by
        calc
          q ∣ n ↔ q ∣ (n / p) * p := Iff.of_eq (congrArg (fun a : ℕ => q ∣ a) he.symm)
          _ ↔ q ∣ n / p := by rw [hq.dvd_mul]; simp [hnp]
      exact hdiv.trans (h4 q hq hqp)
    · simp [strip, hd, hn]

/-- Scan in increasing prime order, stopping at the first missing prime. -/
def scan (fuel : ℕ) : List ℕ → ℕ → Bool
  | [], n => n == 1
  | p::ps, n =>
      if n = 1 then true
      else if p ∣ n then scan fuel ps (strip p fuel n)
      else false

def PrefixSupport (ps : List ℕ) (n : ℕ) : Prop :=
  ∃ k : ℕ, k ≤ ps.length ∧
    ∀ q : ℕ, q.Prime → (q ∣ n ↔ q ∈ ps.take k)

private theorem eq_one_of_no_prime {n : ℕ}
    (h : ∀ q : ℕ, q.Prime → ¬ q ∣ n) : n = 1 := by
  by_contra hn
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hn
  exact h q hq hd

/-- The scan accepts precisely a prefix support, including the empty
prefix for 1. The list need not be sorted for this structural theorem. -/
theorem scan_spec (fuel : ℕ) (ps : List ℕ)
    (hnd : ps.Nodup) (hp : ∀ p ∈ ps, p.Prime)
    {n : ℕ} (hn : 0 < n) (hb : n < 2^fuel) :
    scan fuel ps n = true ↔ PrefixSupport ps n := by
  induction ps generalizing n with
  | nil =>
    constructor
    · intro h
      have he : n = 1 := by simpa [scan] using h
      subst n
      exact ⟨0, by simp, by intro q hq; simp [hq.not_dvd_one]⟩
    · rintro ⟨k,hk,hs⟩
      have he : n = 1 := eq_one_of_no_prime (fun q hq => by
        have hh := hs q hq
        simpa using hh)
      simp [scan, he]
  | cons p ps ih =>
    obtain ⟨hnot,hnd'⟩ := List.nodup_cons.mp hnd
    have hprime := hp p (by simp)
    have hprime' : ∀ q ∈ ps, q.Prime := fun q hq => hp q (by simp [hq])
    by_cases h1 : n = 1
    · subst n
      simp only [scan, if_true, true_iff]
      exact ⟨0, by simp, by intro q hq; simp [hq.not_dvd_one]⟩
    · by_cases hd : p ∣ n
      · obtain ⟨hpos,hle,hnp,hother⟩ := strip_spec fuel hprime hn hb
        simp only [scan, if_neg h1, if_pos hd]
        rw [ih hnd' hprime' hpos (hle.trans_lt hb)]
        constructor
        · rintro ⟨k,hk,hs⟩
          refine ⟨k+1, by simpa using hk, ?_⟩
          intro q hq
          by_cases he : q = p
          · subst q
            simp [hd]
          · have hiff := (hother q hq he).trans (hs q hq)
            simpa [List.take_succ_cons, he] using hiff
        · rintro ⟨k,hk,hs⟩
          cases k with
          | zero =>
            have hh := (hs p hprime).mp hd
            simp at hh
          | succ k =>
            refine ⟨k, by simpa using hk, ?_⟩
            intro q hq
            by_cases he : q = p
            · subst q
              have htake : p ∉ ps.take k :=
                fun h => hnot (List.mem_of_mem_take h)
              simp [hnp, htake]
            · have hiff := (hother q hq he).symm.trans (hs q hq)
              simpa [List.take_succ_cons, he] using hiff
      · simp only [scan, if_neg h1, if_neg hd, Bool.false_eq_true, false_iff]
        rintro ⟨k,hk,hs⟩
        cases k with
        | zero =>
          apply h1
          apply eq_one_of_no_prime
          intro q hq
          have hh := hs q hq
          simpa using hh
        | succ k =>
          exact hd ((hs p hprime).mpr (by simp))

def primes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31]

theorem primes_nodup : primes.Nodup := by decide +kernel

theorem primes_prime : ∀ p ∈ primes, p.Prime := by decide +kernel

/-- Every possible cutoff below 37 corresponds to one of the prefixes. -/
theorem cutoff_prefix :
    ∀ b : Fin 37, ∃ k : Fin 12,
      (primes.take k.val).toFinset = (b.val+1).primesBelow := by
  decide +kernel

/-- Every nonempty prefix is the prime support of a cutoff at least 2. -/
theorem prefix_cutoff :
    ∀ k : Fin 12, 0 < k.val → ∃ b : Fin 37,
      2 ≤ b.val ∧ (primes.take k.val).toFinset = (b.val+1).primesBelow := by
  decide +kernel

/-- A prime-complete input smaller than the twelfth primorial has
a cutoff below 37. This uses only divisibility, not factoring. -/
theorem cutoff_lt_37 {n b : ℕ} (hn : 0 < n) (hb : n < 7420738134810)
    (hs : ∀ p : ℕ, p.Prime → (p ∣ n ↔ p ≤ b)) : b < 37 := by
  by_contra h
  let s : Finset ℕ := (primes ++ [37]).toFinset
  have hsp : ∀ p ∈ s, p.Prime ∧ p ≤ 37 := by decide +kernel
  have hd : (∏ p ∈ s, p) ∣ n := by
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (hsp p hp).1.prime
    · intro p hp
      exact (hs p (hsp p hp).1).mpr (by have := (hsp p hp).2; omega)
  have he : (∏ p ∈ s, p) = 7420738134810 := by decide +kernel
  rw [he] at hd
  have := Nat.le_of_dvd hn hd
  omega

theorem scan_primeComplete_iff {n : ℕ} (hn : 1 < n) (hb : n < 2^39) :
    scan 39 primes n = true ↔ IsPrimeComplete n := by
  rw [scan_spec 39 primes primes_nodup primes_prime (by omega) hb]
  constructor
  · rintro ⟨k,hk,hs⟩
    have hk' : k < 12 := by
      have hl : primes.length = 11 := by decide
      omega
    have hpos : 0 < k := by
      by_contra h
      have hz : k = 0 := by omega
      subst k
      have he := eq_one_of_no_prime (fun q hq => by
        have hh := hs q hq
        simpa using hh)
      omega
    obtain ⟨b,hb2,he⟩ := prefix_cutoff ⟨k,hk'⟩ hpos
    refine ⟨b.val,hb2,?_⟩
    intro q hq
    rw [hs q hq, ← List.mem_toFinset, he, Nat.mem_primesBelow]
    exact ⟨fun h => by omega, fun h => ⟨by omega,hq⟩⟩
  · rintro ⟨b,hb2,hs⟩
    have hbound : n < 7420738134810 := by omega
    have hblt := cutoff_lt_37 (by omega) hbound hs
    obtain ⟨k,he⟩ := cutoff_prefix ⟨b,hblt⟩
    have hl : primes.length = 11 := by decide
    refine ⟨k.val, by have := k.isLt; omega, ?_⟩
    intro q hq
    rw [hs q hq, ← List.mem_toFinset, he, Nat.mem_primesBelow]
    change q ≤ b ↔ q < b+1 ∧ q.Prime
    exact ⟨fun h => ⟨by omega,hq⟩, fun h => by omega⟩

def pairSieve (m : ℕ) : Bool := scan 39 primes (m*(m+1))

theorem pairSieve_spec {m : ℕ} (hm : 0 < m) (hb : m ≤ 633555) :
    pairSieve m = true ↔ Brocard.PairPrimeComplete m := by
  have hn : 1 < m*(m+1) := by nlinarith
  have hmul : m*(m+1) ≤ 633555*(633555+1) := by gcongr
  have hbound : m*(m+1) < 2^39 := by omega
  exact scan_primeComplete_iff hn hbound

/-- The chunk is evaluated as a list filter, not a finite-set inclusion. -/
def chunk (lo len : ℕ) : List ℕ :=
  ((List.range len).map (fun i => lo+i)).filter pairSieve

theorem mem_chunk {lo len m : ℕ} :
    m ∈ chunk lo len ↔ lo ≤ m ∧ m < lo+len ∧ pairSieve m = true := by
  unfold chunk
  rw [List.mem_filter]
  constructor
  · rintro ⟨hm,hcheck⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    have := List.mem_range.mp hi
    exact ⟨by omega, by omega, hcheck⟩
  · rintro ⟨hlo,hhi,hcheck⟩
    refine ⟨List.mem_map.mpr ⟨m-lo, List.mem_range.mpr (by omega), by omega⟩, hcheck⟩

end PrimeComplete.Track0.KernelSieve
