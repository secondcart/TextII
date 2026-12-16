import Game.Topics.Maps

World "Maps"
Level 25
Title "合成の結合律"

Introduction "括弧の付け方を変えても作用順序 f、g、h は変わりません。定義上 rfl でも証明できますが、ここでは数学的証明に沿います。"

/-- 合成の結合律。表示された命題を証明してください。 -/
Statement {α β γ δ : Type*} (f : α → β) (g : β → γ) (h : γ → δ) : h ∘ (g ∘ f) = (h ∘ g) ∘ f := by
  Hint "写像の外延性を使います。"
  Hint (hidden := true) "入力例：`funext x`。変数名は画面に合わせてください。"
  funext x
  Hint "両辺の合成を展開します。"
  Hint (hidden := true) "入力例：`change h (g (f x)) = h (g (f x))`。変数名は画面に合わせてください。"
  change h (g (f x)) = h (g (f x))
  Hint "同じ値の等号を示します。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

Conclusion "結合律と可換律は異なる性質です。\n\n### 証明の流れとLeanの対応\n1. 任意の入力での値の一致を示す。 写像の外延性を使います。 Lean：`funext x`\n2. 定義上等しい具体的な式に読み替える。 両辺の合成を展開します。 Lean：`change h (g (f x)) = h (g (f x))`\n3. 両辺が定義上等しいことを確認する。 同じ値の等号を示します。 Lean：`rfl`"
