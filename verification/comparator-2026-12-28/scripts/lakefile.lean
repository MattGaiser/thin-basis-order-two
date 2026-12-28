import Lake
open Lake DSL

package thin_basis where
  -- No extra options: the sources were checked with Lean's default options.

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "0df444a360eaa60ab8c11dca51a86af692955474"

/-- The proof. `Basis.Main` is the entry point; building it builds the 99 `Basis.*` modules it
imports (100 modules in total). -/
@[default_target]
lean_lib Basis where
  roots := #[`Basis.Main]
  globs := #[.submodules `Basis]

-- Added locally for comparator: expose the unmodified trusted statement files as modules.
lean_lib Statement where
  srcDir := "reference"

lean_lib Corollary where
  srcDir := "reference"
