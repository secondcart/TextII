import Game.Topics.Bijections

World "Bijections"
Level 16
Title "左逆写像があれば単射"

Introduction "左逆写像の条件は任意の x について g (f x) = x です。講座の calc を一手ずつの書き換えに直しています。"

/-- 左逆写像があれば単射。 -/
Statement {α β : Type*} {f : α → β} {g : β → α} (hl : Function.LeftInverse g f) : Function.Injective f := by
  Hint "任意の入力 a, b と出力の等号を仮定します。"
  intro a b hab
  Hint "等号の両辺に g を適用します。"
  have heq : g (f a) = g (f b) := congrArg g hab
  Hint "左逆写像の条件で両辺を元の入力に戻します。"
  rw [hl a, hl b] at heq
  Hint "得られた a = b が目標です。"
  exact heq

NewDefinition Function.LeftInverse
NewTheorem TextII.inverseLeft

Conclusion "左逆写像が存在すれば単射性が従います。"
