import Game.Topics.Maps

World "Maps"
Level 25
Title "合成の結合律"

Introduction "
括弧の付け方を変えても作用順序 f、g、h は変わりません。定義上 `rfl` でも証明できますが、ここでは数学的証明に沿います。
"

/-- 合成の結合律。 -/
Statement {α β γ δ : Type*} (f : α → β) (g : β → γ) (h : γ → δ) : h ∘ (g ∘ f) = (h ∘ g) ∘ f := by
  Hint "写像の外延性を使います。"
  Hint (hidden := true) "入力例　`funext x`"
  funext x
  Hint "同じ値の等号を示します。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

Conclusion "
### 証明を振り返る
三つの写像の合成は、どちらの括弧付けでも同じ順序で入力を渡します。各点で同じ値を返すので、括弧の位置は結果に影響しません。
"
