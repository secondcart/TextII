import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 35
Title "閉区間から半開区間への単射"

Introduction "
二つの区間を一度に全単射で結ぶ必要はありません。片方向ずつ、それぞれの終域をはみ出さない単射を用意しましょう。

2で割った値が等しければ元の値が等しいことを利用します。
"

/-- 閉区間から半開区間への単射。 -/
Statement : Function.Injective TextII.closedToHalf := by
  Hint (strict := true) "出力が等しい二つの入力を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "部分型の値の等号を取り出します。途中で使う `↑{a} / 2 = ↑{b} / 2` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h : {a}.val / 2 = {b}.val / 2 := congrArg Subtype.val {hab}`"
  have h : a.val / 2 = b.val / 2 := congrArg Subtype.val hab
  Hint (strict := true) "入力の値の等号を示せば十分です。"
  Hint (hidden := true) (strict := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint (strict := true) "分母2を考慮して等号を導きます。"
  Hint (hidden := true) (strict := true) "入力例　`linarith`"
  linarith

NewTheorem TextII.closedHalfBounds
NewDefinition TextII.closedToHalf

Conclusion "
### 証明を振り返る
半分にした値が一致すれば、2 倍して元の値を復元できます。閉区間全体を半開区間の中に重なりなく入れられました。
"
