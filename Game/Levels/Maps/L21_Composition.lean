import Game.Topics.Maps

World "Maps"
Level 21
Title "写像の合成の定義"

Introduction "
g ∘ f は f を先に作用させ、その出力に g を作用させます。f の終域と g の定義域が一致しています。
"

/-- 写像の合成の定義。 -/
Statement {α β γ : Type*} (f : α → β) (g : β → γ) (x : α) : (g ∘ f) x = g (f x) := by
  Hint (strict := true) "右側の写像から適用する定義そのものです。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewTheorem TextII.rangeRestrict

Conclusion "
### 証明を振り返る
合成 g ∘ f では x をまず f に入れ、その出力を g に渡します。右側の写像が先に作用します。
"
