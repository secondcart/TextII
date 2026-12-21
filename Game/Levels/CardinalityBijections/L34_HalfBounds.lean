import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 34
Title "縮小写像の値が半開区間に属する"

Introduction "
第33問と逆向きに、右端の 1 も含めて全点を半開区間へ収めたいとします。各点を半分にすると、右端でも厳密な不等式が成り立ちますか。
"

/-- 縮小写像の値が半開区間に属する。 -/
Statement (x : TextII.ClosedInterval) : 0 ≤ x.val / 2 ∧ x.val / 2 < 1 := by
  Hint "下限と上限を別々に証明します。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "{x} が0以上であることを使います。"
  Hint (hidden := true) "入力例　`linarith [{x}.property.1]`"
  linarith [x.property.1]
  Hint "{x} が1以下であることを使います。"
  Hint (hidden := true) "入力例　`linarith [{x}.property.2]`"
  linarith [x.property.2]

NewTheorem TextII.halfToClosedInj

Conclusion "
### 証明を振り返る
`0 ≤ x ≤ 1` なら `0 ≤ x / 2 ≤ 1 / 2` です。右端の像も 1 より小さいため、どの点の像も半開区間に入ります。
"
