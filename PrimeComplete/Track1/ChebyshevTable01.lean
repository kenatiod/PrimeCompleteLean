import PrimeComplete.Track1.ChebyshevTable00

/-! Consecutive, independently checked blocks of at most 64 integers.
Prefix counts and products are assembled by the Mathlib addition lemmas. -/
namespace PrimeComplete.R17
open scoped BigOperators

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_282_283 : Nat.count (fun i => Nat.Prime (282+i)) 1 = 0 := by
  rw [prime_count_block_eq (by norm_num : 282+1 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_282_283 :
    (∏ p ∈ (Finset.Ico 282 283).filter Nat.Prime, p) = 1 := by
  rw [prime_product_block_eq (by norm_num : 283 ≤ 3969)]
  decide +kernel

theorem table_count_283 : Nat.count Nat.Prime 283 = 60 := by
  calc
    Nat.count Nat.Prime 283 =
        Nat.count Nat.Prime 282 + Nat.count (fun i => Nat.Prime (282+i)) 1 :=
      Nat.count_add Nat.Prime 282 1
    _ = _ := by rw [table_count_282, table_block_count_282_283] <;> decide +kernel

theorem table_product_283 : _root_.primorial 282 = 24647906487115793512432470614609487044327490547070674282967249490409801198254927547005559122946385681862066942895590 := by
  calc
    _root_.primorial 282 =
        _root_.primorial 281 * (∏ p ∈ (Finset.Ico 282 283).filter Nat.Prime, p) :=
      _root_.primorial_add 281 1
    _ = _ := by rw [table_product_282, table_block_product_282_283] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_283_293 : Nat.count (fun i => Nat.Prime (283+i)) 10 = 1 := by
  rw [prime_count_block_eq (by norm_num : 283+10 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_283_293 :
    (∏ p ∈ (Finset.Ico 283 293).filter Nat.Prime, p) = 283 := by
  rw [prime_product_block_eq (by norm_num : 293 ≤ 3969)]
  decide +kernel

theorem table_count_293 : Nat.count Nat.Prime 293 = 61 := by
  calc
    Nat.count Nat.Prime 293 =
        Nat.count Nat.Prime 283 + Nat.count (fun i => Nat.Prime (283+i)) 10 :=
      Nat.count_add Nat.Prime 283 10
    _ = _ := by rw [table_count_283, table_block_count_283_293] <;> decide +kernel

theorem table_product_293 : _root_.primorial 292 = 6975357535853769564018389183934484833544679824821000822079731605785973739106144495802573231793827147966964944839451970 := by
  calc
    _root_.primorial 292 =
        _root_.primorial 282 * (∏ p ∈ (Finset.Ico 283 293).filter Nat.Prime, p) :=
      _root_.primorial_add 282 10
    _ = _ := by rw [table_product_283, table_block_product_283_293] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_293_294 : Nat.count (fun i => Nat.Prime (293+i)) 1 = 1 := by
  rw [prime_count_block_eq (by norm_num : 293+1 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_293_294 :
    (∏ p ∈ (Finset.Ico 293 294).filter Nat.Prime, p) = 293 := by
  rw [prime_product_block_eq (by norm_num : 294 ≤ 3969)]
  decide +kernel

theorem table_count_294 : Nat.count Nat.Prime 294 = 62 := by
  calc
    Nat.count Nat.Prime 294 =
        Nat.count Nat.Prime 293 + Nat.count (fun i => Nat.Prime (293+i)) 1 :=
      Nat.count_add Nat.Prime 293 1
    _ = _ := by rw [table_count_293, table_block_count_293_294] <;> decide +kernel

theorem table_product_294 : _root_.primorial 293 = 2043779758005154482257388030892804056228591188672553240869361360495290305558100337270153956915591354354320728837959427210 := by
  calc
    _root_.primorial 293 =
        _root_.primorial 292 * (∏ p ∈ (Finset.Ico 293 294).filter Nat.Prime, p) :=
      _root_.primorial_add 292 1
    _ = _ := by rw [table_product_293, table_block_product_293_294] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_294_307 : Nat.count (fun i => Nat.Prime (294+i)) 13 = 0 := by
  rw [prime_count_block_eq (by norm_num : 294+13 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_294_307 :
    (∏ p ∈ (Finset.Ico 294 307).filter Nat.Prime, p) = 1 := by
  rw [prime_product_block_eq (by norm_num : 307 ≤ 3969)]
  decide +kernel

theorem table_count_307 : Nat.count Nat.Prime 307 = 62 := by
  calc
    Nat.count Nat.Prime 307 =
        Nat.count Nat.Prime 294 + Nat.count (fun i => Nat.Prime (294+i)) 13 :=
      Nat.count_add Nat.Prime 294 13
    _ = _ := by rw [table_count_294, table_block_count_294_307] <;> decide +kernel

theorem table_product_307 : _root_.primorial 306 = 2043779758005154482257388030892804056228591188672553240869361360495290305558100337270153956915591354354320728837959427210 := by
  calc
    _root_.primorial 306 =
        _root_.primorial 293 * (∏ p ∈ (Finset.Ico 294 307).filter Nat.Prime, p) :=
      _root_.primorial_add 293 13
    _ = _ := by rw [table_product_294, table_block_product_294_307] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_307_308 : Nat.count (fun i => Nat.Prime (307+i)) 1 = 1 := by
  rw [prime_count_block_eq (by norm_num : 307+1 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_307_308 :
    (∏ p ∈ (Finset.Ico 307 308).filter Nat.Prime, p) = 307 := by
  rw [prime_product_block_eq (by norm_num : 308 ≤ 3969)]
  decide +kernel

theorem table_count_308 : Nat.count Nat.Prime 308 = 63 := by
  calc
    Nat.count Nat.Prime 308 =
        Nat.count Nat.Prime 307 + Nat.count (fun i => Nat.Prime (307+i)) 1 :=
      Nat.count_add Nat.Prime 307 1
    _ = _ := by rw [table_count_307, table_block_count_307_308] <;> decide +kernel

theorem table_product_308 : _root_.primorial 307 = 627440385707582426053018125484090845262177494922473844946893937672054123806336803541937264773086545786776463753253544153470 := by
  calc
    _root_.primorial 307 =
        _root_.primorial 306 * (∏ p ∈ (Finset.Ico 307 308).filter Nat.Prime, p) :=
      _root_.primorial_add 306 1
    _ = _ := by rw [table_product_307, table_block_product_307_308] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_308_311 : Nat.count (fun i => Nat.Prime (308+i)) 3 = 0 := by
  rw [prime_count_block_eq (by norm_num : 308+3 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_308_311 :
    (∏ p ∈ (Finset.Ico 308 311).filter Nat.Prime, p) = 1 := by
  rw [prime_product_block_eq (by norm_num : 311 ≤ 3969)]
  decide +kernel

theorem table_count_311 : Nat.count Nat.Prime 311 = 63 := by
  calc
    Nat.count Nat.Prime 311 =
        Nat.count Nat.Prime 308 + Nat.count (fun i => Nat.Prime (308+i)) 3 :=
      Nat.count_add Nat.Prime 308 3
    _ = _ := by rw [table_count_308, table_block_count_308_311] <;> decide +kernel

theorem table_product_311 : _root_.primorial 310 = 627440385707582426053018125484090845262177494922473844946893937672054123806336803541937264773086545786776463753253544153470 := by
  calc
    _root_.primorial 310 =
        _root_.primorial 307 * (∏ p ∈ (Finset.Ico 308 311).filter Nat.Prime, p) :=
      _root_.primorial_add 307 3
    _ = _ := by rw [table_product_308, table_block_product_308_311] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_311_312 : Nat.count (fun i => Nat.Prime (311+i)) 1 = 1 := by
  rw [prime_count_block_eq (by norm_num : 311+1 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_311_312 :
    (∏ p ∈ (Finset.Ico 311 312).filter Nat.Prime, p) = 311 := by
  rw [prime_product_block_eq (by norm_num : 312 ≤ 3969)]
  decide +kernel

theorem table_count_312 : Nat.count Nat.Prime 312 = 64 := by
  calc
    Nat.count Nat.Prime 312 =
        Nat.count Nat.Prime 311 + Nat.count (fun i => Nat.Prime (311+i)) 1 :=
      Nat.count_add Nat.Prime 311 1
    _ = _ := by rw [table_count_311, table_block_count_311_312] <;> decide +kernel

theorem table_product_312 : _root_.primorial 311 = 195133959955058134502488637025552252876537200920889365778484014616008832503770745901542489344429915739687480227261852231729170 := by
  calc
    _root_.primorial 311 =
        _root_.primorial 310 * (∏ p ∈ (Finset.Ico 311 312).filter Nat.Prime, p) :=
      _root_.primorial_add 310 1
    _ = _ := by rw [table_product_311, table_block_product_311_312] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_312_317 : Nat.count (fun i => Nat.Prime (312+i)) 5 = 1 := by
  rw [prime_count_block_eq (by norm_num : 312+5 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_312_317 :
    (∏ p ∈ (Finset.Ico 312 317).filter Nat.Prime, p) = 313 := by
  rw [prime_product_block_eq (by norm_num : 317 ≤ 3969)]
  decide +kernel

theorem table_count_317 : Nat.count Nat.Prime 317 = 65 := by
  calc
    Nat.count Nat.Prime 317 =
        Nat.count Nat.Prime 312 + Nat.count (fun i => Nat.Prime (312+i)) 5 :=
      Nat.count_add Nat.Prime 312 5
    _ = _ := by rw [table_count_312, table_block_count_312_317] <;> decide +kernel

theorem table_product_317 : _root_.primorial 316 = 61076929465933196099278943388997855150356143888238371488665496574810764573680243467182799164806563626522181311132959748531230210 := by
  calc
    _root_.primorial 316 =
        _root_.primorial 311 * (∏ p ∈ (Finset.Ico 312 317).filter Nat.Prime, p) :=
      _root_.primorial_add 311 5
    _ = _ := by rw [table_product_312, table_block_product_312_317] <;> decide +kernel

end PrimeComplete.R17
