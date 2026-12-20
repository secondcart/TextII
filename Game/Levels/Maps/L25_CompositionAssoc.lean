import Game.Topics.Maps

World "Maps"
Level 25
Title "合成の結合律"

Introduction "
第24問では作用する順番を入れ替えました。今度は f、g、h の順を保ったまま、どの二つを先に合成するかだけを変えます。入力の通り道は変わるでしょうか。
"

/-- 合成の結合律。 -/
Statement {α β γ δ : Type*} (f : α → β) (g : β → γ) (h : γ → δ) : h ∘ (g ∘ f) = (h ∘ g) ∘ f := by
  Hint "写像の外延性を使います。"
  Hint (hidden := true) "入力例　`funext x`"
  funext x
  Hint "左右で {x} が通る写像の順をたどり、括弧を外したときの値を比べます。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

Conclusion "
### 証明を振り返る
三つの写像の合成は、どちらの括弧付けでも同じ順序で入力を渡します。各点で同じ値を返すので、括弧の位置は結果に影響しません。
"
