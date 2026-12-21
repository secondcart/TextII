import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 35
Title "閉区間から半開区間への単射"

Introduction "
第34問で作れると分かった写像で、二つの点が重なることはありますか。半分にした後の等式を元の値の比較に戻しましょう。
"

/-- 閉区間から半開区間への単射。 -/
Statement : Function.Injective TextII.closedToHalf := by
  Hint "出力が等しい二つの入力を取ります。"
  Hint (hidden := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "部分型の値の等号を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`have h : {a}.val / 2 = {b}.val / 2 := congrArg Subtype.val {hab}`"
  have h : a.val / 2 = b.val / 2 := congrArg Subtype.val hab
  Hint "入力の値の等号を示せば十分です。"
  Hint (hidden := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint "分母2を考慮して等号を導きます。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith

NewTheorem TextII.closedHalfBounds
NewDefinition TextII.closedToHalf

Conclusion "
### 証明を振り返る
出力が等しければ `a / 2 = b / 2` です。両辺を 2 倍して実数としての値が一致するので、閉区間の元としても一致します。
"
