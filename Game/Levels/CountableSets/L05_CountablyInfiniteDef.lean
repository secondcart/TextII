import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 5
Title "可算無限性の定義"

Introduction "
「可算」は自然数へ単射があることです。有限の型もここに含みます。自然数と全単射がある場合だけを「可算無限」と呼びます。

左側から右側を導くときと、右側から左側を導くときで、使える仮定はどう変わるでしょうか。
"

/-- 可算無限性の定義。 -/
Statement (α : Type*) : TextII.CountablyInfinite α ↔ Nonempty (ℕ ≃ α) := by
  Hint (strict := true) "前回の濃度の一致の定義を展開すると同じ命題になります。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.CountablyInfinite
NewTheorem TextII.subsetCountable

Conclusion "
### 証明を振り返る
可算無限とは自然数全体と全単射を持つことです。ここでは重複も欠番もない番号付けを求めます。
"
