import Game.Topics.Maps

World "Maps"
Level 25
Title "合成の結合律"

Introduction "括弧の付け方を変えても作用順序 f、g、h は変わりません。定義上 rfl でも証明できますが、ここでは数学的証明に沿います。"

/-- 合成の結合律。表示された命題を証明してください。 -/
Statement {α β γ δ : Type*} (f : α → β) (g : β → γ) (h : γ → δ) : h ∘ (g ∘ f) = (h ∘ g) ∘ f := by
  Hint "写像の外延性を使います。"
  funext x
  Hint "両辺の合成を展開します。"
  change h (g (f x)) = h (g (f x))
  Hint "同じ値の等号を示します。"
  rfl

Conclusion "結合律と可換律は異なる性質です。"
