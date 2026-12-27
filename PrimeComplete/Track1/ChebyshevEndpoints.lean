import PrimeComplete.Track1.ChebyshevTable11

/-! All endpoint identities and primorial inequalities for the fourteen
intervals. Prime counts and products come from the checked block chain. -/
namespace PrimeComplete.R17
open ExactThreshold

theorem prime_59 : orderPrime 59 = 277 :=
  orderPrime_eq_of_count (by decide)
    ((smallPrime_iff (by norm_num : 277 < 3969)).mp (by decide +kernel))
    table_count_277

theorem prime_60 : orderPrime 60 = 281 :=
  orderPrime_eq_of_count (by decide)
    ((smallPrime_iff (by norm_num : 281 < 3969)).mp (by decide +kernel))
    table_count_281

theorem prime_61 : orderPrime 61 = 283 :=
  orderPrime_eq_of_count (by decide)
    ((smallPrime_iff (by norm_num : 283 < 3969)).mp (by decide +kernel))
    table_count_283

theorem prime_62 : orderPrime 62 = 293 :=
  orderPrime_eq_of_count (by decide)
    ((smallPrime_iff (by norm_num : 293 < 3969)).mp (by decide +kernel))
    table_count_293

theorem prime_63 : orderPrime 63 = 307 :=
  orderPrime_eq_of_count (by decide)
    ((smallPrime_iff (by norm_num : 307 < 3969)).mp (by decide +kernel))
    table_count_307

theorem prime_64 : orderPrime 64 = 311 :=
  orderPrime_eq_of_count (by decide)
    ((smallPrime_iff (by norm_num : 311 < 3969)).mp (by decide +kernel))
    table_count_311

theorem prime_66 : orderPrime 66 = 317 :=
  orderPrime_eq_of_count (by decide)
    ((smallPrime_iff (by norm_num : 317 < 3969)).mp (by decide +kernel))
    table_count_317

theorem prime_67 : orderPrime 67 = 331 :=
  orderPrime_eq_of_count (by decide)
    ((smallPrime_iff (by norm_num : 331 < 3969)).mp (by decide +kernel))
    table_count_331

theorem prime_68 : orderPrime 68 = 337 :=
  orderPrime_eq_of_count (by decide)
    ((smallPrime_iff (by norm_num : 337 < 3969)).mp (by decide +kernel))
    table_count_337

theorem prime_69 : orderPrime 69 = 347 :=
  orderPrime_eq_of_count (by decide)
    ((smallPrime_iff (by norm_num : 347 < 3969)).mp (by decide +kernel))
    table_count_347

theorem prime_72 : orderPrime 72 = 359 :=
  orderPrime_eq_of_count (by decide)
    ((smallPrime_iff (by norm_num : 359 < 3969)).mp (by decide +kernel))
    table_count_359

theorem prime_73 : orderPrime 73 = 367 :=
  orderPrime_eq_of_count (by decide)
    ((smallPrime_iff (by norm_num : 367 < 3969)).mp (by decide +kernel))
    table_count_367

theorem prime_79 : orderPrime 79 = 401 :=
  orderPrime_eq_of_count (by decide)
    ((smallPrime_iff (by norm_num : 401 < 3969)).mp (by decide +kernel))
    table_count_401

theorem prime_80 : orderPrime 80 = 409 :=
  orderPrime_eq_of_count (by decide)
    ((smallPrime_iff (by norm_num : 409 < 3969)).mp (by decide +kernel))
    table_count_409

theorem prime_91 : orderPrime 91 = 467 :=
  orderPrime_eq_of_count (by decide)
    ((smallPrime_iff (by norm_num : 467 < 3969)).mp (by decide +kernel))
    table_count_467

theorem prime_92 : orderPrime 92 = 479 :=
  orderPrime_eq_of_count (by decide)
    ((smallPrime_iff (by norm_num : 479 < 3969)).mp (by decide +kernel))
    table_count_479

theorem prime_110 : orderPrime 110 = 601 :=
  orderPrime_eq_of_count (by decide)
    ((smallPrime_iff (by norm_num : 601 < 3969)).mp (by decide +kernel))
    table_count_601

theorem prime_111 : orderPrime 111 = 607 :=
  orderPrime_eq_of_count (by decide)
    ((smallPrime_iff (by norm_num : 607 < 3969)).mp (by decide +kernel))
    table_count_607

theorem prime_146 : orderPrime 146 = 839 :=
  orderPrime_eq_of_count (by decide)
    ((smallPrime_iff (by norm_num : 839 < 3969)).mp (by decide +kernel))
    table_count_839

theorem prime_147 : orderPrime 147 = 853 :=
  orderPrime_eq_of_count (by decide)
    ((smallPrime_iff (by norm_num : 853 < 3969)).mp (by decide +kernel))
    table_count_853

theorem prime_221 : orderPrime 221 = 1381 :=
  orderPrime_eq_of_count (by decide)
    ((smallPrime_iff (by norm_num : 1381 < 3969)).mp (by decide +kernel))
    table_count_1381

theorem prime_222 : orderPrime 222 = 1399 :=
  orderPrime_eq_of_count (by decide)
    ((smallPrime_iff (by norm_num : 1399 < 3969)).mp (by decide +kernel))
    table_count_1399

theorem prime_419 : orderPrime 419 = 2897 :=
  orderPrime_eq_of_count (by decide)
    ((smallPrime_iff (by norm_num : 2897 < 3969)).mp (by decide +kernel))
    table_count_2897

theorem prime_420 : orderPrime 420 = 2903 :=
  orderPrime_eq_of_count (by decide)
    ((smallPrime_iff (by norm_num : 2903 < 3969)).mp (by decide +kernel))
    table_count_2903

theorem prime_539 : orderPrime 539 = 3889 :=
  orderPrime_eq_of_count (by decide)
    ((smallPrime_iff (by norm_num : 3889 < 3969)).mp (by decide +kernel))
    table_count_3889

theorem prime_540 : orderPrime 540 = 3907 :=
  orderPrime_eq_of_count (by decide)
    ((smallPrime_iff (by norm_num : 3907 < 3969)).mp (by decide +kernel))
    table_count_3907

theorem primorial_59_bound : (2 : ℕ)^374 ≤ _root_.primorial 277 := by
  rw [table_product_278]
  decide +kernel

theorem primorial_60_bound : (2 : ℕ)^380 ≤ _root_.primorial 281 := by
  rw [table_product_282]
  decide +kernel

theorem primorial_62_bound : (2 : ℕ)^390 ≤ _root_.primorial 293 := by
  rw [table_product_294]
  decide +kernel

theorem primorial_63_bound : (2 : ℕ)^404 ≤ _root_.primorial 307 := by
  rw [table_product_308]
  decide +kernel

theorem primorial_64_bound : (2 : ℕ)^414 ≤ _root_.primorial 311 := by
  rw [table_product_312]
  decide +kernel

theorem primorial_67_bound : (2 : ℕ)^432 ≤ _root_.primorial 331 := by
  rw [table_product_332]
  decide +kernel

theorem primorial_69_bound : (2 : ℕ)^452 ≤ _root_.primorial 347 := by
  rw [table_product_348]
  decide +kernel

theorem primorial_73_bound : (2 : ℕ)^490 ≤ _root_.primorial 367 := by
  rw [table_product_368]
  decide +kernel

theorem primorial_80_bound : (2 : ℕ)^546 ≤ _root_.primorial 409 := by
  rw [table_product_410]
  decide +kernel

theorem primorial_92_bound : (2 : ℕ)^652 ≤ _root_.primorial 479 := by
  rw [table_product_480]
  decide +kernel

theorem primorial_111_bound : (2 : ℕ)^824 ≤ _root_.primorial 607 := by
  rw [table_product_608]
  decide +kernel

theorem primorial_147_bound : (2 : ℕ)^1162 ≤ _root_.primorial 853 := by
  rw [table_product_854]
  decide +kernel

theorem primorial_222_bound : (2 : ℕ)^1928 ≤ _root_.primorial 1399 := by
  rw [table_product_1400]
  decide +kernel

theorem primorial_420_bound : (2 : ℕ)^2354 ≤ _root_.primorial 2903 := by
  rw [table_product_2904]
  decide +kernel

end PrimeComplete.R17
