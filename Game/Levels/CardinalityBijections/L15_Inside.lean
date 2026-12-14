import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 15
Title "条件分岐：A* の中での値"

Introduction "if ha : P then ... else ... は分岐内で条件の証明を利用できます。真の場合には dif_pos を使います。"

/-- 条件分岐：A* の中での値。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∈ TextII.sbStar f g) : TextII.sbMap f g a = f a := by
  Hint "古典的な条件判定を利用します。"
  classical
  Hint "証明に依存する条件分岐を展開します。"
  unfold TextII.sbMap
  Hint "ha により真の分岐を選びます。"
  rw [dif_pos ha]

NewTheorem TextII.sbOutsideRange dif_pos
NewDefinition TextII.sbMap

Conclusion "ここで証明した内容を次の問題でも利用します。"
