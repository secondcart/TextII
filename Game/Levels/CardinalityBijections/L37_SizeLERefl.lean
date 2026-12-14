import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 37
Title "濃度の比較：反射性"

Introduction "恒等写像の単射性を利用します。"

/-- 濃度の比較：反射性。 -/
Statement (α : Type*) : TextII.SizeLE α α := by
  Hint "恒等写像を選びます。"
  apply TextII.sizeLEOfInj (id : α → α)
  Hint "恒等写像の値の等号を仮定します。"
  intro a b h
  Hint "値の等号は入力の等号そのものです。"
  exact h

NewTheorem TextII.intervalSameSize

Conclusion "ここで証明した内容を次の問題でも利用します。"
