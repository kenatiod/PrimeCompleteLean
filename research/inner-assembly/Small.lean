import M0
import M1
import M2
import M3
import M4
import M5
import M6
import M7
import M8
import M9
open PrimeComplete.Track2.InnerCert
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem glue {x : ℕ} {xs : List ℕ} (h : subsetScan censusTree 3 x xs = true)
    (k : subsetScan censusTree 4 1 xs = true) : subsetScan censusTree 4 1 (x::xs) = true := by
  rw [subsetScan, Bool.and_eq_true,one_mul]
  exact ⟨h,k⟩
theorem smallDone : SmallCheck censusTree := small_of_scan (glue part0 (glue part1 (glue part2 (glue part3 (glue part4 (glue part5 (glue part6 (glue part7 (glue part8 (glue part9 (glue part10 (glue part11 (glue part12 (glue part13 (glue part14 (glue part15 (glue part16 (glue part17 (glue part18 (glue part19 (glue part20 (glue part21 (glue part22 (glue part23 (glue part24 (glue part25 (glue part26 (glue part27 (glue part28 (glue part29 (glue part30 (glue part31 (glue part32 (glue part33 (glue part34 (glue part35 (glue part36 (glue part37 (glue part38 (glue part39 (glue part40 (by decide +kernel : subsetScan censusTree 4 1 [] = true))))))))))))))))))))))))))))))))))))))))))
#print axioms smallDone
