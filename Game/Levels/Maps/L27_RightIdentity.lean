import Game.Topics.Maps

World "Maps"
Level 27
Title "恒等写像との合成：右"

Introduction "定義域の恒等写像を f の前に作用させます。"

/-- 恒等写像との合成：右。表示された命題を証明してください。 -/
Statement {α β : Type*} (f : α → β) : f ∘ id = f := by
  Hint "任意の入力で値を比較します。"
  funext x
  Hint "id x は x そのものです。"
  rfl

NewTheorem TextII.mapIdComp

Conclusion "逆写像を学ぶための準備です。"
