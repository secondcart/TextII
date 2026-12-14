import Game.Topics.Maps

World "Maps"
Level 26
Title "恒等写像との合成：左"

Introduction "終域の恒等写像を f の後に作用させます。"

/-- 恒等写像との合成：左。表示された命題を証明してください。 -/
Statement {α β : Type*} (f : α → β) : id ∘ f = f := by
  Hint "任意の入力で値を比較します。"
  funext x
  Hint "id は f x をそのまま返します。"
  rfl

NewTheorem TextII.mapCompAssoc

Conclusion "元の写像と等しいです。"
