import Game.Topics.Maps

World "Maps"
Level 19
Title "部分集合の像の所属条件"

Introduction "
第12問の `Set.range f` では定義域全体から入力を探しました。`Set.image f S` は S の元から得られる出力の集合で、`f '' S` とも書きます。入力にどの条件が加わりますか。
"

/-- 部分集合の像の所属条件。 -/
Statement {α β : Type*} (f : α → β) (S : Set α) (y : β) : y ∈ Set.image f S ↔ ∃ x ∈ S, f x = y := by
  Hint "出力 {y} を作る入力が {S} に属する条件は、右辺のどこにありますか。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition Set.image

Conclusion "
### 証明を振り返る
S の像に y が入るには、f x = y を満たす入力を S の中で見つける必要があります。定義域全体の像に比べて所属条件が一つ増えます。
"
