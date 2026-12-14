import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 33
Title "半開区間から閉区間への単射"

Introduction "半開区間の元は閉区間にも属します。包含写像の等号は値の等号を与えます。"

/-- 半開区間から閉区間への単射。 -/
Statement : Function.Injective TextII.halfToClosed := by
  Hint "二つの入力と出力の等号を取ります。"
  intro a b hab
  Hint "部分型の等号を値の等号に帰着します。"
  apply Subtype.ext
  Hint "`congrArg` に閉区間の元から実数値を取り出す写像 `fun x : TextII.ClosedInterval => x.val` を渡します。出力の値の等号は入力の値の等号と定義上同じです。"
  exact congrArg (fun x : TextII.ClosedInterval => x.val) hab

NewTheorem TextII.succPairSwap
NewDefinition TextII.HalfInterval TextII.ClosedInterval TextII.halfToClosed

Conclusion "ここで証明した内容を次の問題でも利用します。"
