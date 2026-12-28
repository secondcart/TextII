import Game.Topics.Implications
import Mathlib.Data.Set.Basic
import Mathlib.Basic.ExistsUnique
import Mathlib.Tactic.Push

/-- `push Not at h` は仮定 h に現れる否定を内側へ移します。一般の全称量化の否定は古典論理を使います。 -/
TacticDoc push
/-- `le_of_lt : a < b → a ≤ b`

厳密な不等式 `h : a < b` が分かっていれば、`exact le_of_lt h` で等号を許す不等式を示せます。 -/
TheoremDoc le_of_lt as "狭義不等式から広義不等式（le_of_lt）"
/-- `not_le : ¬ a ≤ b ↔ b < a`

線形順序で `h : ¬ a ≤ b` に `rw [not_le] at h` を使うと、`h : b < a` になります。向きが逆になり、等号が外れます。 -/
TheoremDoc not_le as "広義不等式の否定（not_le）"
/-- `Nat.zero_lt_succ n : 0 < n + 1`

自然数 n の後続は必ず正です。`⟨n + 1, Nat.zero_lt_succ n⟩` で正の自然数の値とその証明を組にできます。 -/
TheoremDoc Nat.zero_lt_succ as "後者の正性（Nat.zero_lt_succ）"
/-- `ExistsUnique P = (∃ x, P x ∧ ∀ y, P y → y = x)`

`∃! x, P x` と書きます。`refine ⟨a, ?_, ?_⟩` で候補 a を選んだら、`P a` と、条件を満たすすべての y に対する `y = a` を示します。 -/
DefinitionDoc ExistsUnique as "一意存在（ExistsUnique）"

/-- `Set.univ : Set α`

`Set.univ : Set α` は型 `α` のすべての元を含む全体集合です。どの `x : α` も `x ∈ Set.univ` を満たします。 -/
DefinitionDoc Set.univ as "全体集合（Set.univ）"
/-- `Set.forall_mem_univ : (∀ x ∈ Set.univ, P x) ↔ ∀ x, P x`

`rw [Set.forall_mem_univ]` で量化の範囲を型全体に書き換えます。すべての x が `Set.univ` に属するので、所属の仮定を省けます。 -/
TheoremDoc Set.forall_mem_univ as "全体集合での全称量化（Set.forall_mem_univ）"
/-- `Set.exists_mem_univ : (∃ x ∈ Set.univ, P x) ↔ ∃ x, P x`

`rw [Set.exists_mem_univ]` で量化の範囲を型全体に書き換えます。どの証人も `Set.univ` に属するので、所属条件を省けます。 -/
TheoremDoc Set.exists_mem_univ as "全体集合での存在量化（Set.exists_mem_univ）"
