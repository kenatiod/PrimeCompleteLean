import PrimeComplete.Track1.ChebyshevTable01

/-! Consecutive, independently checked blocks of at most 64 integers.
Prefix counts and products are assembled by the Mathlib addition lemmas. -/
namespace PrimeComplete.R17
open scoped BigOperators

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_317_331 : Nat.count (fun i => Nat.Prime (317+i)) 14 = 1 := by
  rw [prime_count_block_eq (by norm_num : 317+14 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_317_331 :
    (∏ p ∈ (Finset.Ico 317 331).filter Nat.Prime, p) = 317 := by
  rw [prime_product_block_eq (by norm_num : 331 ≤ 3969)]
  decide +kernel

theorem table_count_331 : Nat.count Nat.Prime 331 = 66 := by
  calc
    Nat.count Nat.Prime 331 =
        Nat.count Nat.Prime 317 + Nat.count (fun i => Nat.Prime (317+i)) 14 :=
      Nat.count_add Nat.Prime 317 14
    _ = _ := by rw [table_count_317, table_block_count_317_331] <;> decide +kernel

theorem table_product_331 : _root_.primorial 330 = 19361386640700823163471425054312320082662897612571563761906962414215012369856637179096947335243680669607531475629148240284399976570 := by
  calc
    _root_.primorial 330 =
        _root_.primorial 316 * (∏ p ∈ (Finset.Ico 317 331).filter Nat.Prime, p) :=
      _root_.primorial_add 316 14
    _ = _ := by rw [table_product_317, table_block_product_317_331] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_331_332 : Nat.count (fun i => Nat.Prime (331+i)) 1 = 1 := by
  rw [prime_count_block_eq (by norm_num : 331+1 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_331_332 :
    (∏ p ∈ (Finset.Ico 331 332).filter Nat.Prime, p) = 331 := by
  rw [prime_product_block_eq (by norm_num : 332 ≤ 3969)]
  decide +kernel

theorem table_count_332 : Nat.count Nat.Prime 332 = 67 := by
  calc
    Nat.count Nat.Prime 332 =
        Nat.count Nat.Prime 331 + Nat.count (fun i => Nat.Prime (331+i)) 1 :=
      Nat.count_add Nat.Prime 331 1
    _ = _ := by rw [table_count_331, table_block_count_331_332] <;> decide +kernel

theorem table_product_332 : _root_.primorial 331 = 6408618978071972467109041692977377947361419109761187605191204559105169094422546906281089567965658301640092918433248067534136392244670 := by
  calc
    _root_.primorial 331 =
        _root_.primorial 330 * (∏ p ∈ (Finset.Ico 331 332).filter Nat.Prime, p) :=
      _root_.primorial_add 330 1
    _ = _ := by rw [table_product_331, table_block_product_331_332] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_332_337 : Nat.count (fun i => Nat.Prime (332+i)) 5 = 0 := by
  rw [prime_count_block_eq (by norm_num : 332+5 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_332_337 :
    (∏ p ∈ (Finset.Ico 332 337).filter Nat.Prime, p) = 1 := by
  rw [prime_product_block_eq (by norm_num : 337 ≤ 3969)]
  decide +kernel

theorem table_count_337 : Nat.count Nat.Prime 337 = 67 := by
  calc
    Nat.count Nat.Prime 337 =
        Nat.count Nat.Prime 332 + Nat.count (fun i => Nat.Prime (332+i)) 5 :=
      Nat.count_add Nat.Prime 332 5
    _ = _ := by rw [table_count_332, table_block_count_332_337] <;> decide +kernel

theorem table_product_337 : _root_.primorial 336 = 6408618978071972467109041692977377947361419109761187605191204559105169094422546906281089567965658301640092918433248067534136392244670 := by
  calc
    _root_.primorial 336 =
        _root_.primorial 331 * (∏ p ∈ (Finset.Ico 332 337).filter Nat.Prime, p) :=
      _root_.primorial_add 331 5
    _ = _ := by rw [table_product_332, table_block_product_332_337] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_337_347 : Nat.count (fun i => Nat.Prime (337+i)) 10 = 1 := by
  rw [prime_count_block_eq (by norm_num : 337+10 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_337_347 :
    (∏ p ∈ (Finset.Ico 337 347).filter Nat.Prime, p) = 337 := by
  rw [prime_product_block_eq (by norm_num : 347 ≤ 3969)]
  decide +kernel

theorem table_count_347 : Nat.count Nat.Prime 347 = 68 := by
  calc
    Nat.count Nat.Prime 347 =
        Nat.count Nat.Prime 337 + Nat.count (fun i => Nat.Prime (337+i)) 10 :=
      Nat.count_add Nat.Prime 337 10
    _ = _ := by rw [table_count_337, table_block_count_337_347] <;> decide +kernel

theorem table_product_347 : _root_.primorial 346 = 2159704595610254721415747050533376368260798239989520222949435936418441984820398307416727184404426847652711313512004598759003964186453790 := by
  calc
    _root_.primorial 346 =
        _root_.primorial 336 * (∏ p ∈ (Finset.Ico 337 347).filter Nat.Prime, p) :=
      _root_.primorial_add 336 10
    _ = _ := by rw [table_product_337, table_block_product_337_347] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_347_348 : Nat.count (fun i => Nat.Prime (347+i)) 1 = 1 := by
  rw [prime_count_block_eq (by norm_num : 347+1 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_347_348 :
    (∏ p ∈ (Finset.Ico 347 348).filter Nat.Prime, p) = 347 := by
  rw [prime_product_block_eq (by norm_num : 348 ≤ 3969)]
  decide +kernel

theorem table_count_348 : Nat.count Nat.Prime 348 = 69 := by
  calc
    Nat.count Nat.Prime 348 =
        Nat.count Nat.Prime 347 + Nat.count (fun i => Nat.Prime (347+i)) 1 :=
      Nat.count_add Nat.Prime 347 1
    _ = _ := by rw [table_count_347, table_block_count_347_348] <;> decide +kernel

theorem table_product_348 : _root_.primorial 347 = 749417494676758388331264226535081599786496989276363517363454269937199368732678212673604332988336116135490825788665595769374375572699465130 := by
  calc
    _root_.primorial 347 =
        _root_.primorial 346 * (∏ p ∈ (Finset.Ico 347 348).filter Nat.Prime, p) :=
      _root_.primorial_add 346 1
    _ = _ := by rw [table_product_347, table_block_product_347_348] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_348_359 : Nat.count (fun i => Nat.Prime (348+i)) 11 = 2 := by
  rw [prime_count_block_eq (by norm_num : 348+11 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_348_359 :
    (∏ p ∈ (Finset.Ico 348 359).filter Nat.Prime, p) = 123197 := by
  rw [prime_product_block_eq (by norm_num : 359 ≤ 3969)]
  decide +kernel

theorem table_count_359 : Nat.count Nat.Prime 359 = 71 := by
  calc
    Nat.count Nat.Prime 359 =
        Nat.count Nat.Prime 348 + Nat.count (fun i => Nat.Prime (348+i)) 11 :=
      Nat.count_add Nat.Prime 348 11
    _ = _ := by rw [table_count_348, table_block_count_348_359] <;> decide +kernel

theorem table_product_359 : _root_.primorial 358 = 92325987091692603167246758916442447848897069587880156248625475693453150629759757766750033011164044499544063264686235401999614947429856005620610 := by
  calc
    _root_.primorial 358 =
        _root_.primorial 347 * (∏ p ∈ (Finset.Ico 348 359).filter Nat.Prime, p) :=
      _root_.primorial_add 347 11
    _ = _ := by rw [table_product_348, table_block_product_348_359] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_359_367 : Nat.count (fun i => Nat.Prime (359+i)) 8 = 1 := by
  rw [prime_count_block_eq (by norm_num : 359+8 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_359_367 :
    (∏ p ∈ (Finset.Ico 359 367).filter Nat.Prime, p) = 359 := by
  rw [prime_product_block_eq (by norm_num : 367 ≤ 3969)]
  decide +kernel

theorem table_count_367 : Nat.count Nat.Prime 367 = 72 := by
  calc
    Nat.count Nat.Prime 367 =
        Nat.count Nat.Prime 359 + Nat.count (fun i => Nat.Prime (359+i)) 8 :=
      Nat.count_add Nat.Prime 359 8
    _ = _ := by rw [table_count_359, table_block_count_359_367] <;> decide +kernel

theorem table_product_367 : _root_.primorial 366 = 33145029365917644537041586451002838777754047982048976093256545773949681076083753038263261851007891975336318712022358509317861766127318306017798990 := by
  calc
    _root_.primorial 366 =
        _root_.primorial 358 * (∏ p ∈ (Finset.Ico 359 367).filter Nat.Prime, p) :=
      _root_.primorial_add 358 8
    _ = _ := by rw [table_product_359, table_block_product_359_367] <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_count_367_368 : Nat.count (fun i => Nat.Prime (367+i)) 1 = 1 := by
  rw [prime_count_block_eq (by norm_num : 367+1 ≤ 3969)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem table_block_product_367_368 :
    (∏ p ∈ (Finset.Ico 367 368).filter Nat.Prime, p) = 367 := by
  rw [prime_product_block_eq (by norm_num : 368 ≤ 3969)]
  decide +kernel

theorem table_count_368 : Nat.count Nat.Prime 368 = 73 := by
  calc
    Nat.count Nat.Prime 368 =
        Nat.count Nat.Prime 367 + Nat.count (fun i => Nat.Prime (367+i)) 1 :=
      Nat.count_add Nat.Prime 367 1
    _ = _ := by rw [table_count_367, table_block_count_367_368] <;> decide +kernel

theorem table_product_368 : _root_.primorial 367 = 12164225777291775545094262227518041831435735609411974226225152299039532954922737365042617099319896354948428967312205572919655268168725818308532229330 := by
  calc
    _root_.primorial 367 =
        _root_.primorial 366 * (∏ p ∈ (Finset.Ico 367 368).filter Nat.Prime, p) :=
      _root_.primorial_add 366 1
    _ = _ := by rw [table_product_367, table_block_product_367_368] <;> decide +kernel

end PrimeComplete.R17
