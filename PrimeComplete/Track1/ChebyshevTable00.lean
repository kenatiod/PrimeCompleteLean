import PrimeComplete.Track1.ChebyshevPrimeTablePilot

/-! Consecutive, independently checked blocks of at most 64 integers.
Prefix counts and products are assembled by the Mathlib addition lemmas. -/
namespace PrimeComplete.R17
open scoped BigOperators

theorem table_count_1 : Nat.count Nat.Prime 1 = 0 := by decide +kernel

theorem table_product_1 : _root_.primorial 0 = 1 := by simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_1_65 : Nat.count (fun i => Nat.Prime (1+i)) 64 = 18 := by
  rw [prime_count_block_eq (by norm_num : 1+64 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_1_65 :
    (∏ p ∈ (Finset.Ico 1 65).filter Nat.Prime, p) = 117288381359406970983270 := by
  rw [prime_product_block_eq (by norm_num : 65 ≤ 3969)]
  decide +kernel

theorem table_count_65 : Nat.count Nat.Prime 65 = 18 := by
  calc
    Nat.count Nat.Prime 65 =
        Nat.count Nat.Prime 1 + Nat.count (fun i => Nat.Prime (1+i)) 64 :=
      Nat.count_add Nat.Prime 1 64
    _ = _ := by rw [table_count_1, table_block_count_1_65] <;> decide +kernel

theorem table_product_65 : _root_.primorial 64 = 117288381359406970983270 := by
  calc
    _root_.primorial 64 =
        _root_.primorial 0 * (∏ p ∈ (Finset.Ico 1 65).filter Nat.Prime, p) :=
      _root_.primorial_add 0 64
    _ = _ := by rw [table_product_1, table_block_product_1_65] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_65_129 : Nat.count (fun i => Nat.Prime (65+i)) 64 = 13 := by
  rw [prime_count_block_eq (by norm_num : 65+64 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_65_129 :
    (∏ p ∈ (Finset.Ico 65 129).filter Nat.Prime, p) = 34227405074603836560875299 := by
  rw [prime_product_block_eq (by norm_num : 129 ≤ 3969)]
  decide +kernel

theorem table_count_129 : Nat.count Nat.Prime 129 = 31 := by
  calc
    Nat.count Nat.Prime 129 =
        Nat.count Nat.Prime 65 + Nat.count (fun i => Nat.Prime (65+i)) 64 :=
      Nat.count_add Nat.Prime 65 64
    _ = _ := by rw [table_count_65, table_block_count_65_129] <;> decide +kernel

theorem table_product_129 : _root_.primorial 128 = 4014476939333036189094441199026045136645885247730 := by
  calc
    _root_.primorial 128 =
        _root_.primorial 64 * (∏ p ∈ (Finset.Ico 65 129).filter Nat.Prime, p) :=
      _root_.primorial_add 64 64
    _ = _ := by rw [table_product_65, table_block_product_65_129] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_129_193 : Nat.count (fun i => Nat.Prime (129+i)) 64 = 12 := by
  rw [prime_count_block_eq (by norm_num : 129+64 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_129_193 :
    (∏ p ∈ (Finset.Ico 129 193).filter Nat.Prime, p) = 256793888096697409033264943 := by
  rw [prime_product_block_eq (by norm_num : 193 ≤ 3969)]
  decide +kernel

theorem table_count_193 : Nat.count Nat.Prime 193 = 43 := by
  calc
    Nat.count Nat.Prime 193 =
        Nat.count Nat.Prime 129 + Nat.count (fun i => Nat.Prime (129+i)) 64 :=
      Nat.count_add Nat.Prime 129 64
    _ = _ := by rw [table_count_129, table_block_count_129_193] <;> decide +kernel

theorem table_product_193 : _root_.primorial 192 = 1030893141925860008499560888835674370998623848299590975192766715520279329390 := by
  calc
    _root_.primorial 192 =
        _root_.primorial 128 * (∏ p ∈ (Finset.Ico 129 193).filter Nat.Prime, p) :=
      _root_.primorial_add 128 64
    _ = _ := by rw [table_product_129, table_block_product_129_193] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_193_257 : Nat.count (fun i => Nat.Prime (193+i)) 64 = 11 := by
  rw [prime_count_block_eq (by norm_num : 193+64 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_193_257 :
    (∏ p ∈ (Finset.Ico 193 257).filter Nat.Prime, p) = 62340438891512738845905557 := by
  rw [prime_product_block_eq (by norm_num : 257 ≤ 3969)]
  decide +kernel

theorem table_count_257 : Nat.count Nat.Prime 257 = 54 := by
  calc
    Nat.count Nat.Prime 257 =
        Nat.count Nat.Prime 193 + Nat.count (fun i => Nat.Prime (193+i)) 64 :=
      Nat.count_add Nat.Prime 193 64
    _ = _ := by rw [table_count_193, table_block_count_193_257] <;> decide +kernel

theorem table_product_257 : _root_.primorial 256 = 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230 := by
  calc
    _root_.primorial 256 =
        _root_.primorial 192 * (∏ p ∈ (Finset.Ico 193 257).filter Nat.Prime, p) :=
      _root_.primorial_add 192 64
    _ = _ := by rw [table_product_193, table_block_product_193_257] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_257_277 : Nat.count (fun i => Nat.Prime (257+i)) 20 = 4 := by
  rw [prime_count_block_eq (by norm_num : 257+20 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_257_277 :
    (∏ p ∈ (Finset.Ico 257 277).filter Nat.Prime, p) = 4927316309 := by
  rw [prime_product_block_eq (by norm_num : 277 ≤ 3969)]
  decide +kernel

theorem table_count_277 : Nat.count Nat.Prime 277 = 58 := by
  calc
    Nat.count Nat.Prime 277 =
        Nat.count Nat.Prime 257 + Nat.count (fun i => Nat.Prime (257+i)) 20 :=
      Nat.count_add Nat.Prime 257 20
    _ = _ := by rw [table_count_257, table_block_count_257_277] <;> decide +kernel

theorem table_product_277 : _root_.primorial 276 = 316660540451402206051523961799780143689087330537799173695893334666158783075592938409825136155637880209438531070 := by
  calc
    _root_.primorial 276 =
        _root_.primorial 256 * (∏ p ∈ (Finset.Ico 257 277).filter Nat.Prime, p) :=
      _root_.primorial_add 256 20
    _ = _ := by rw [table_product_257, table_block_product_257_277] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_277_278 : Nat.count (fun i => Nat.Prime (277+i)) 1 = 1 := by
  rw [prime_count_block_eq (by norm_num : 277+1 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_277_278 :
    (∏ p ∈ (Finset.Ico 277 278).filter Nat.Prime, p) = 277 := by
  rw [prime_product_block_eq (by norm_num : 278 ≤ 3969)]
  decide +kernel

theorem table_count_278 : Nat.count Nat.Prime 278 = 59 := by
  calc
    Nat.count Nat.Prime 278 =
        Nat.count Nat.Prime 277 + Nat.count (fun i => Nat.Prime (277+i)) 1 :=
      Nat.count_add Nat.Prime 277 1
    _ = _ := by rw [table_count_277, table_block_count_277_278] <;> decide +kernel

theorem table_product_278 : _root_.primorial 277 = 87714969705038411076272137418539099801877190558970371113762453702525982911939243939521562715111692818014473106390 := by
  calc
    _root_.primorial 277 =
        _root_.primorial 276 * (∏ p ∈ (Finset.Ico 277 278).filter Nat.Prime, p) :=
      _root_.primorial_add 276 1
    _ = _ := by rw [table_product_277, table_block_product_277_278] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_278_281 : Nat.count (fun i => Nat.Prime (278+i)) 3 = 0 := by
  rw [prime_count_block_eq (by norm_num : 278+3 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_278_281 :
    (∏ p ∈ (Finset.Ico 278 281).filter Nat.Prime, p) = 1 := by
  rw [prime_product_block_eq (by norm_num : 281 ≤ 3969)]
  decide +kernel

theorem table_count_281 : Nat.count Nat.Prime 281 = 59 := by
  calc
    Nat.count Nat.Prime 281 =
        Nat.count Nat.Prime 278 + Nat.count (fun i => Nat.Prime (278+i)) 3 :=
      Nat.count_add Nat.Prime 278 3
    _ = _ := by rw [table_count_278, table_block_count_278_281] <;> decide +kernel

theorem table_product_281 : _root_.primorial 280 = 87714969705038411076272137418539099801877190558970371113762453702525982911939243939521562715111692818014473106390 := by
  calc
    _root_.primorial 280 =
        _root_.primorial 277 * (∏ p ∈ (Finset.Ico 278 281).filter Nat.Prime, p) :=
      _root_.primorial_add 277 3
    _ = _ := by rw [table_product_278, table_block_product_278_281] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_281_282 : Nat.count (fun i => Nat.Prime (281+i)) 1 = 1 := by
  rw [prime_count_block_eq (by norm_num : 281+1 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_281_282 :
    (∏ p ∈ (Finset.Ico 281 282).filter Nat.Prime, p) = 281 := by
  rw [prime_product_block_eq (by norm_num : 282 ≤ 3969)]
  decide +kernel

theorem table_count_282 : Nat.count Nat.Prime 282 = 60 := by
  calc
    Nat.count Nat.Prime 282 =
        Nat.count Nat.Prime 281 + Nat.count (fun i => Nat.Prime (281+i)) 1 :=
      Nat.count_add Nat.Prime 281 1
    _ = _ := by rw [table_count_281, table_block_count_281_282] <;> decide +kernel

theorem table_product_282 : _root_.primorial 281 = 24647906487115793512432470614609487044327490547070674282967249490409801198254927547005559122946385681862066942895590 := by
  calc
    _root_.primorial 281 =
        _root_.primorial 280 * (∏ p ∈ (Finset.Ico 281 282).filter Nat.Prime, p) :=
      _root_.primorial_add 280 1
    _ = _ := by rw [table_product_281, table_block_product_281_282] <;> decide +kernel

end PrimeComplete.R17
