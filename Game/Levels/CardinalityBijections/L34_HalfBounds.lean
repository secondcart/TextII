import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 34
Title "縮小写像の値が半開区間に属する"

Introduction "閉区間の元を2で割ると0以上1未満になります。"

/-- 縮小写像の値が半開区間に属する。 -/
Statement (x : TextII.ClosedInterval) : 0 ≤ x.val / 2 ∧ x.val / 2 < 1 := by
  Hint "下限と上限を別々に証明します。"
  constructor
  Hint "x が0以上であることを使います。"
  linarith [x.property.1]
  Hint "x が1以下であることを使います。"
  linarith [x.property.2]

NewTheorem TextII.halfToClosedInj

Conclusion "ここで証明した内容を次の問題でも利用します。"
