import Lake
open Lake DSL
package brw where
  -- Mathlib is pinned for reproducible checking.
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.29.0"
lean_lib BRW
