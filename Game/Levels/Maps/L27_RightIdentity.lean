import Game.Topics.Maps

World "Maps"
Level 27
Title "恒等写像との合成：右"

Introduction "定義域の恒等写像を f の前に作用させます。"

/-- 恒等写像との合成：右。表示された命題を証明してください。 -/
Statement {α β : Type*} (f : α → β) : f ∘ id = f := by
  Hint "任意の入力で値を比較します。"
  Hint (hidden := true) "入力例：`funext x`。変数名は画面に合わせてください。"
  funext x
  Hint "id x は x そのものです。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewTheorem TextII.mapIdComp

Conclusion "逆写像を学ぶための準備です。\n\n### 証明の流れとLeanの対応\n1. 任意の入力での値の一致を示す。 任意の入力で値を比較します。 Lean：`funext x`\n2. 両辺が定義上等しいことを確認する。 id x は x そのものです。 Lean：`rfl`"
