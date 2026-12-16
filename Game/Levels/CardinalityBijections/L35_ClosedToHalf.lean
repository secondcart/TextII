import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 35
Title "閉区間から半開区間への単射"

Introduction "2で割った値が等しければ元の値が等しいことを利用します。"

/-- 閉区間から半開区間への単射。 -/
Statement : Function.Injective TextII.closedToHalf := by
  Hint "出力が等しい二つの入力を取ります。"
  Hint (hidden := true) "入力例：`intro a b hab`。変数名は画面に合わせてください。"
  intro a b hab
  Hint (strict := true) "部分型の値の等号を取り出します。"
  Hint (hidden := true) "入力例：`have h : a.val / 2 = b.val / 2 := congrArg Subtype.val hab`。変数名は画面に合わせてください。"
  have h : a.val / 2 = b.val / 2 := congrArg Subtype.val hab
  Hint "入力の値の等号を示せば十分です。"
  Hint (hidden := true) "入力例：`apply Subtype.ext`。変数名は画面に合わせてください。"
  apply Subtype.ext
  Hint "値の等号を明示します。"
  Hint (hidden := true) "入力例：`change a.val = b.val`。変数名は画面に合わせてください。"
  change a.val = b.val
  Hint "分母2を考慮して等号を導きます。"
  Hint (hidden := true) "入力例：`linarith`。変数名は画面に合わせてください。"
  linarith

NewTheorem TextII.closedHalfBounds
NewDefinition TextII.closedToHalf

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 出力が等しい二つの入力を取ります。 Lean：`intro a b hab`\n2. 後で利用する中間結果を証明する。 部分型の値の等号を取り出します。 Lean：`have h : a.val / 2 = b.val / 2 := congrArg Subtype.val hab`\n3. 結論を導く定理の前提を新たな目標とする。 入力の値の等号を示せば十分です。 Lean：`apply Subtype.ext`\n4. 定義上等しい具体的な式に読み替える。 値の等号を明示します。 Lean：`change a.val = b.val`\n5. 線形の等式・不等式から結論を導く。 分母2を考慮して等号を導きます。 Lean：`linarith`"
