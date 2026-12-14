import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 36
Title "半開区間と閉区間の濃度は等しい"

Introduction "二方向の単射を構成したので定理18.3を適用できます。真部分集合でも濃度が等しいことがあります。"

/-- 半開区間と閉区間の濃度は等しい。 -/
Statement : TextII.SameSize TextII.HalfInterval TextII.ClosedInterval := by
  Hint "二方向の単射から全単射を得ます。"
  rcases TextII.schroederBernstein TextII.halfToClosed TextII.closedToHalf TextII.halfToClosedInj TextII.closedToHalfInj with ⟨h, hh⟩
  Hint "Equiv を作って濃度の一致を示します。"
  exact ⟨Equiv.ofBijective h hh⟩

NewTheorem TextII.closedToHalfInj

Conclusion "ここで証明した内容を次の問題でも利用します。"
