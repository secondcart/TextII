import Game.Topics.Bijections

World "Bijections"
Level 17
Title "右逆写像があれば全射"

Introduction "右逆写像の条件は任意の y について f (g y) = y です。"

/-- 右逆写像があれば全射。 -/
Statement {α β : Type*} {f : α → β} {g : β → α} (hr : Function.RightInverse g f) : Function.Surjective f := by
  Hint "終域の任意の元 y を取ります。"
  intro y
  Hint "右逆写像による値 g y を入力の証人に選びます。"
  refine ⟨g y, ?_⟩
  Hint "右逆写像の条件 f (g y) = y を使います。"
  exact hr y

NewDefinition Function.RightInverse

Conclusion "右逆写像が存在すれば全射性が従います。"
