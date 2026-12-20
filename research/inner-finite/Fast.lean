import PrimeComplete.Track2.Scan
namespace PrimeComplete.Track2.InnerCert
set_option maxHeartbeats 0
set_option maxRecDepth 32768

def residue (q x : ℕ) : ℕ := (x%q)^(q/2)%q
def cmp (q x y : ℕ) : Bool := residue q ((q-3)*x) == residue q y

theorem cmp_ok {q x y : ℕ} (hp : Nat.Prime q) (hq : 3 < q)
    (h : jacobiSym (-3*(x:ℤ)) q = jacobiSym (y:ℤ) q) : cmp q x y = true := by
  let : Fact q.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym, ← jacobiSym.legendreSym.to_jacobiSym] at h
  have he := congrArg (fun z : ℤ => (z : ZMod q)) h
  change (legendreSym q (-3*(x:ℤ)) : ZMod q) = (legendreSym q (y:ℤ) : ZMod q) at he
  rw [legendreSym.eq_pow,legendreSym.eq_pow] at he
  have hn : (((q-3)*x : ℕ) : ZMod q) = ((-3*(x:ℤ) : ℤ) : ZMod q) := by
    rw [Nat.cast_mul,Nat.cast_sub hq.le,ZMod.natCast_self]
    push_cast
    ring
  have hpow : ((((q-3)*x)^(q/2) : ℕ) : ZMod q) = ((y^(q/2) : ℕ) : ZMod q) := by
    rw [Nat.cast_pow,Nat.cast_pow,hn]
    simpa using he
  have hv := congrArg ZMod.val hpow
  rw [ZMod.val_natCast,ZMod.val_natCast] at hv
  unfold cmp residue
  rw [← Nat.pow_mod,← Nat.pow_mod]
  exact beq_iff_eq.mpr hv

def visit (f : ℕ → List ℕ → Bool) : List ℕ → Bool
  | [] => true
  | x::xs => f x xs && visit f xs

theorem visit_ok {f : ℕ → List ℕ → Bool} {xs l : List ℕ} (sub : l.Sublist xs)
    (ok : visit f xs = true) {a : ℕ} {v : List ℕ} (e : l = a::v) :
    ∃ rest, v.Sublist rest ∧ f a rest = true := by
  induction sub with
  | slnil => contradiction
  | cons x sub ih =>
    rw [visit,Bool.and_eq_true] at ok
    exact ih ok.2 e
  | cons_cons x sub ih =>
    rw [visit,Bool.and_eq_true] at ok
    cases e
    exact ⟨_,sub,ok.1⟩

def pass5 (a b c r t B : ℕ) : Bool :=
  B%8 == (5*(a*b*c))%8 && cmp a (B/a) (b*c) && cmp b (B/b) (a*c) &&
    cmp c (B/c) (a*b) && cmp r B (a*b*c) && cmp t B (a*b*c)

def sweep (tree : IndexTree) (R : ℕ) (xs : List ℕ) : Bool :=
  visit (fun a l => visit (fun b m => visit (fun c n => visit (fun r o =>
    visit (fun t _ => !(pass5 a b c r t (R/(2*r*t))) || probe tree (a*b*c*r*t)) o) n) m) l) xs

theorem pass_ok {a b c r t B : ℕ} (h : [a,b,c,r,t].Sublist pool)
    (hs : signs a b c r t B) : pass5 a b c r t B = true := by
  have hp : ∀ q ∈ pool, Nat.Prime q ∧ 3 < q := by decide +kernel
  have hq : ∀ q ∈ [a,b,c,r,t], Nat.Prime q ∧ 3 < q := fun q hm => hp q (h.subset hm)
  simp at hq
  obtain ⟨ha,hb,hc,hr,ht⟩ := hq
  obtain ⟨h8,sa,sb,sc,sr,st⟩ := hs
  simp only [pass5,Bool.and_eq_true,beq_iff_eq]
  exact ⟨⟨⟨⟨⟨h8,cmp_ok ha.1 ha.2 sa⟩,cmp_ok hb.1 hb.2 sb⟩,cmp_ok hc.1 hc.2 sc⟩,
    cmp_ok hr.1 hr.2 sr⟩,cmp_ok ht.1 ht.2 st⟩

#print axioms pass_ok
#print axioms visit_ok
end PrimeComplete.Track2.InnerCert
