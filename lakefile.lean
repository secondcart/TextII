import Lake
open Lake DSL

def leanVersion : String := s!"v{Lean.versionString}"

require GameServer from git "https://github.com/hhu-adam/GameServer.git" @ "v4.36.0"
require "leanprover-community" / mathlib @ git leanVersion

package Game where
  leanOptions := #[⟨`linter.all, false⟩, ⟨`pp.showLetValues, true⟩, ⟨`tactic.hygienic, false⟩]
  moreLeanArgs := #["-Dtrace.debug=false"]
  moreServerOptions := #[⟨`trace.debug, true⟩]

@[default_target]
lean_lib Game
