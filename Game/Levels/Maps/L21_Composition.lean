import Game.Topics.Maps

World "Maps"
Level 21
Title "写像の合成の定義"

Introduction "g ∘ f は f を先に作用させ、その出力に g を作用させます。f の終域と g の定義域が一致しています。"

/-- 写像の合成の定義。表示された命題を証明してください。 -/
Statement {α β γ : Type*} (f : α → β) (g : β → γ) (x : α) : (g ∘ f) x = g (f x) := by
  Hint "右側の写像から適用する定義そのものです。"
  rfl

NewTheorem TextII.rangeRestrict

Conclusion "合成記号の左右と作用順序を区別します。"
