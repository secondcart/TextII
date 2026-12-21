import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 33
Title "半開区間から閉区間への単射"

Introduction "
右端の 1 を加えると `[0, 1)` の濃度は大きくなるでしょうか。まず各点を同じ実数のまま `[0, 1]` に移し、異なる点が区別できるか調べます。
"

/-- 半開区間から閉区間への単射。 -/
Statement : Function.Injective TextII.halfToClosed := by
  Hint "二つの入力を取り、出力が等しいと仮定します。"
  Hint (hidden := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "閉区間での等式から、実数としての値の等式を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`have heq := congrArg Subtype.val {hab}`"
  have heq := congrArg Subtype.val hab
  Hint "入力の部分型の等号を、実数としての等号に帰着させましょう。"
  Hint (hidden := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint "包含写像は値を変えません。先ほどの等式がそのまま使えます。"
  Hint (hidden := true) "入力例　`exact {heq}`"
  exact heq

NewTheorem TextII.succPairSwap
NewDefinition TextII.HalfInterval TextII.ClosedInterval TextII.halfToClosed

Conclusion "
### 証明を振り返る
包含写像は値を変えません。閉区間で出力が等しければ、実数としての値が等しく、半開区間での入力も一致します。`have` で出力側の値の等式を先に取り出すと、Lean は `Subtype.val` の入力を閉区間の型に決められます。
"
