import Game.Topics.Bijections

World "Bijections"
Level 28
Title "演習14.4(2)-B：終域を変えると全射"

Introduction "終域の元 y は値 y.val と非負性 y.property を備えています。"

/-- 演習14.4(2)-B：終域を変えると全射。 -/
Statement : Function.Surjective TextII.squareToNonneg := by
  Hint "非負実数という部分型の任意の元 y を取ります。"
  Hint (hidden := true) "入力例：`intro y`。変数名は画面に合わせてください。"
  intro y
  Hint "出力の値の平方根を入力の証人として選びます。"
  Hint (hidden := true) "入力例：`refine ⟨Real.sqrt y.val, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨Real.sqrt y.val, ?_⟩
  Hint "部分型の等号を値の等号に帰着します。"
  Hint (hidden := true) "入力例：`apply Subtype.ext`。変数名は画面に合わせてください。"
  apply Subtype.ext
  Hint "写像の定義を展開します。"
  Hint (hidden := true) "入力例：`change (Real.sqrt y.val) ^ 2 = y.val`。変数名は画面に合わせてください。"
  change (Real.sqrt y.val) ^ 2 = y.val
  Hint "y.property が非負性を保証するので平方根の定理を使えます。"
  Hint (hidden := true) "入力例：`exact Real.sq_sqrt y.property`。変数名は画面に合わせてください。"
  exact Real.sq_sqrt y.property


Conclusion "この写像は全射ですが非単射です。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 非負実数という部分型の任意の元 y を取ります。 Lean：`intro y`\n2. 現在のゴールに対応する証明操作を行う。 出力の値の平方根を入力の証人として選びます。 Lean：`refine ⟨Real.sqrt y.val, ?_⟩`\n3. 結論を導く定理の前提を新たな目標とする。 部分型の等号を値の等号に帰着します。 Lean：`apply Subtype.ext`\n4. 定義上等しい具体的な式に読み替える。 写像の定義を展開します。 Lean：`change (Real.sqrt y.val) ^ 2 = y.val`\n5. 得られた証明を現在の結論に適用する。 y.property が非負性を保証するので平方根の定理を使えます。 Lean：`exact Real.sq_sqrt y.property`"
