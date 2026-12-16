import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 34
Title "縮小写像の値が半開区間に属する"

Introduction "
二つの区間を一度に全単射で結ぶ必要はありません。片方向ずつ、それぞれの終域をはみ出さない単射を用意しましょう。

閉区間の元を2で割ると0以上1未満になります。
"

/-- 縮小写像の値が半開区間に属する。 -/
Statement (x : TextII.ClosedInterval) : 0 ≤ x.val / 2 ∧ x.val / 2 < 1 := by
  Hint (strict := true) "下限と上限を別々に証明します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "{x} が0以上であることを使います。"
  Hint (hidden := true) (strict := true) "入力例　`linarith [{x}.property.1]`"
  linarith [x.property.1]
  Hint (strict := true) "{x} が1以下であることを使います。"
  Hint (hidden := true) (strict := true) "入力例　`linarith [{x}.property.2]`"
  linarith [x.property.2]

NewTheorem TextII.halfToClosedInj

Conclusion "
### 証明を振り返る
0 以上 1 以下の数を半分にすると 0 以上 1/2 以下です。特に右端の 1 より真に小さいので半開区間に収まります。
"
