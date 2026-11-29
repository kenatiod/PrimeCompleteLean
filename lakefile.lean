import Lake
open Lake DSL

package PrimeCompleteLean where

-- The pre-PR Mathlib commit compatible with our attributed local Størmer copy.
-- Pin the PR's master merge-base; Størmer.lean is vendored separately.
require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @
  "6c5a9081e9b704f0d366214e1fd5e68e1538a4b2"

@[default_target]
lean_lib PrimeComplete where
