import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 33
Title "半開区間から閉区間への単射"

Introduction "
二つの区間を一度に全単射で結ぶ必要はありません。片方向ずつ、それぞれの終域をはみ出さない単射を用意しましょう。

半開区間の元は閉区間にも属します。包含写像の等号は値の等号を与えます。
"

/-- 半開区間から閉区間への単射。 -/
Statement : Function.Injective TextII.halfToClosed := by
  Hint (strict := true) "二つの入力と出力の等号を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "部分型の等号を値の等号に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint (strict := true) "必要な仮定をそろえて使えば、結論が目標と一致します。"
  Hint (hidden := true) (strict := true) "入力例　`exact congrArg (fun x : TextII.ClosedInterval => x.val) {hab}`"
  exact congrArg (fun x : TextII.ClosedInterval => x.val) hab

NewTheorem TextII.succPairSwap
NewDefinition TextII.HalfInterval TextII.ClosedInterval TextII.halfToClosed

Conclusion "
### 証明を振り返る
半開区間の元は値を変えず閉区間に移せます。異なる数は移した後も異なるので、この包含は単射です。
"
