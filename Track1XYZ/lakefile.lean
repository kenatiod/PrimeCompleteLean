import Lake
open Lake DSL

package PrimeCompleteTrack1 where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @
  "a151a9c425dad802e4e1578282116f26004739b8"

@[default_target]
lean_lib PrimeCompleteTrack1 where
