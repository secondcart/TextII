import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 35
Title "閉区間から半開区間への単射"

Introduction "2で割った値が等しければ元の値が等しいことを利用します。"

/-- 閉区間から半開区間への単射。 -/
Statement : Function.Injective TextII.closedToHalf := by
  Hint "出力が等しい二つの入力を取ります。"
  intro a b hab
  Hint "部分型の値の等号を取り出します。"
  have h : a.val / 2 = b.val / 2 := congrArg Subtype.val hab
  Hint "入力の値の等号を示せば十分です。"
  apply Subtype.ext
  Hint "値の等号を明示します。"
  change a.val = b.val
  Hint "分母2を考慮して等号を導きます。"
  linarith

NewTheorem TextII.closedHalfBounds
NewDefinition TextII.closedToHalf

Conclusion "ここで証明した内容を次の問題でも利用します。"
