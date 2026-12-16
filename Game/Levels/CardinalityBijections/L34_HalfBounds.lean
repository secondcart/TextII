import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 34
Title "縮小写像の値が半開区間に属する"

Introduction "閉区間の元を2で割ると0以上1未満になります。"

/-- 縮小写像の値が半開区間に属する。 -/
Statement (x : TextII.ClosedInterval) : 0 ≤ x.val / 2 ∧ x.val / 2 < 1 := by
  Hint "下限と上限を別々に証明します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "x が0以上であることを使います。"
  Hint (hidden := true) "入力例：`linarith [x.property.1]`。変数名は画面に合わせてください。"
  linarith [x.property.1]
  Hint "x が1以下であることを使います。"
  Hint (hidden := true) "入力例：`linarith [x.property.2]`。変数名は画面に合わせてください。"
  linarith [x.property.2]

NewTheorem TextII.halfToClosedInj

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 下限と上限を別々に証明します。 Lean：`constructor`\n2. 線形の等式・不等式から結論を導く。 x が0以上であることを使います。 Lean：`linarith [x.property.1]`\n3. 線形の等式・不等式から結論を導く。 x が1以下であることを使います。 Lean：`linarith [x.property.2]`"
