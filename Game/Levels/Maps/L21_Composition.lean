import Game.Topics.Maps

World "Maps"
Level 21
Title "写像の合成の定義"

Introduction "g ∘ f は f を先に作用させ、その出力に g を作用させます。f の終域と g の定義域が一致しています。"

/-- 写像の合成の定義。表示された命題を証明してください。 -/
Statement {α β γ : Type*} (f : α → β) (g : β → γ) (x : α) : (g ∘ f) x = g (f x) := by
  Hint "右側の写像から適用する定義そのものです。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewTheorem TextII.rangeRestrict

Conclusion "合成記号の左右と作用順序を区別します。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 右側の写像から適用する定義そのものです。 Lean：`rfl`"
