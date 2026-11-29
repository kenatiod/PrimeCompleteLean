import Lake
open Lake DSL

package PrimeCompleteLean where

-- Mathlib PR #42040, which contains the proposed Størmer formalization.
-- Pin to the exact PR commit; this theorem is NOT merged in Mathlib main.
require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @
  "4fa662b836fcb34933306d69b4842b6a7673542f"

@[default_target]
lean_lib PrimeComplete where
