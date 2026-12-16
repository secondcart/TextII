import Game.Topics.Maps

World "Maps"
Level 19
Title "部分集合の像の所属条件"

Introduction "
部分型の元 x は、値 `x.val` と条件の証明 `x.property` を持ちます。写像に渡す値と所属を示す証拠を区別しましょう。

range は定義域全体の像、image は部分集合の像です。
"

/-- 部分集合の像の所属条件。 -/
Statement {α β : Type*} (f : α → β) (S : Set α) (y : β) : y ∈ Set.image f S ↔ ∃ x ∈ S, f x = y := by
  Hint (strict := true) "Set.image の定義から両辺は同じです。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition Set.image

Conclusion "
### 証明を振り返る
S の像に y が入るには、f x = y を満たす入力を S の中で見つける必要があります。定義域全体の像に比べて所属条件が一つ増えます。
"
