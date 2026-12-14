import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 16
Title "条件分岐：A* の外での値"

Introduction "偽の場合は g の原像を選びます。Classical.choose_spec により原像が条件を満たすことを得ます。"

/-- 条件分岐：A* の外での値。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∉ TextII.sbStar f g) : g (TextII.sbMap f g a) = a := by
  Hint "古典的な条件判定を利用します。"
  classical
  Hint "条件分岐を展開します。"
  unfold TextII.sbMap
  Hint "偽の分岐を選びます。"
  rw [dif_neg ha]
  Hint "選んだ原像の性質を取り出します。"
  exact Classical.choose_spec (TextII.sbOutsideRange f g a ha)

NewTheorem dif_neg TextII.sbInside

Conclusion "ここで証明した内容を次の問題でも利用します。"
