import Lake
open Lake DSL

package «HAomega» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «HAomega» where

@[default_target]
lean_lib «Challenge» where
  roots := #[`Challenge]

@[default_target]
lean_lib «Solution» where
  roots := #[`Solution]
