import Game.Topics.Implications
import Mathlib.Data.Set.Basic
import Mathlib.Basic.ExistsUnique
import Mathlib.Tactic.Push

/-- `push Not at h` は仮定 h に現れる否定を内側へ移します。一般の全称量化の否定は古典論理を使います。 -/
TacticDoc push
/-- `le_of_lt` は a < b から a ≤ b を導きます。 -/
TheoremDoc le_of_lt as "狭義不等式から広義不等式（le_of_lt）"
/-- 線形順序では ¬ a ≤ b と b < a が同値です。 -/
TheoremDoc not_le as "広義不等式の否定（not_le）"
/-- 自然数の後者 n+1 は正です。 -/
TheoremDoc Nat.zero_lt_succ as "後者の正性（Nat.zero_lt_succ）"
/-- ∃! x, P x は P を満たす元が存在し、その元以外に解がないという命題です。 -/
DefinitionDoc ExistsUnique as "一意存在（ExistsUnique）"

/-- `Set.univ : Set α` は型 `α` のすべての元を含む全体集合です。どの `x : α` も `x ∈ Set.univ` を満たします。 -/
DefinitionDoc Set.univ as "全体集合（Set.univ）"
/-- `(∀ x ∈ Set.univ, P x) ↔ ∀ x, P x`
`rw [Set.forall_mem_univ]` で全称量化の範囲を型全体に書き換えます。 -/
TheoremDoc Set.forall_mem_univ as "全体集合での全称量化（Set.forall_mem_univ）"
/-- `(∃ x ∈ Set.univ, P x) ↔ ∃ x, P x`
`rw [Set.exists_mem_univ]` で存在量化の範囲を型全体に書き換えます。 -/
TheoremDoc Set.exists_mem_univ as "全体集合での存在量化（Set.exists_mem_univ）"
