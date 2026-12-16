import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 33
Title "半開区間から閉区間への単射"

Introduction "半開区間の元は閉区間にも属します。包含写像の等号は値の等号を与えます。"

/-- 半開区間から閉区間への単射。 -/
Statement : Function.Injective TextII.halfToClosed := by
  Hint "二つの入力と出力の等号を取ります。"
  Hint (hidden := true) "入力例：`intro a b hab`。変数名は画面に合わせてください。"
  intro a b hab
  Hint "部分型の等号を値の等号に帰着します。"
  Hint (hidden := true) "入力例：`apply Subtype.ext`。変数名は画面に合わせてください。"
  apply Subtype.ext
  Hint "に閉区間の元から実数値を取り出す写像  を渡します。出力の値の等号は入力の値の等号と定義上同じです。"
  Hint (hidden := true) "`congrArg` に閉区間の元から実数値を取り出す写像 `fun x : TextII.ClosedInterval => x.val` を渡します。出力の値の等号は入力の値の等号と定義上同じです。"
  exact congrArg (fun x : TextII.ClosedInterval => x.val) hab

NewTheorem TextII.succPairSwap
NewDefinition TextII.HalfInterval TextII.ClosedInterval TextII.halfToClosed

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 二つの入力と出力の等号を取ります。 Lean：`intro a b hab`\n2. 結論を導く定理の前提を新たな目標とする。 部分型の等号を値の等号に帰着します。 Lean：`apply Subtype.ext`\n3. 得られた証明を現在の結論に適用する。 Lean：`exact congrArg (fun x : TextII.ClosedInterval => x.val) hab`"
