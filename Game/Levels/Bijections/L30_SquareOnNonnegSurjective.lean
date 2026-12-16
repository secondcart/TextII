import Game.Topics.Bijections

World "Bijections"
Level 30
Title "補充：非負実数上の平方は全射"

Introduction "今度は入力も部分型です。平方根が非負である証明も必要です。"

/-- 補充：非負実数上の平方は全射。 -/
Statement : Function.Surjective TextII.squareOnNonneg := by
  Hint "任意の非負実数 y を取ります。"
  Hint (hidden := true) "入力例：`intro y`。変数名は画面に合わせてください。"
  intro y
  Hint "平方根の値と非負性をまとめ、部分型の元を証人に選びます。"
  Hint (hidden := true) "入力例：`refine ⟨⟨Real.sqrt y.val, Real.sqrt_nonneg _⟩, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨⟨Real.sqrt y.val, Real.sqrt_nonneg _⟩, ?_⟩
  Hint "部分型の等号を値の等号に帰着します。"
  Hint (hidden := true) "入力例：`apply Subtype.ext`。変数名は画面に合わせてください。"
  apply Subtype.ext
  Hint "写像の定義を展開します。"
  Hint (hidden := true) "入力例：`change (Real.sqrt y.val) ^ 2 = y.val`。変数名は画面に合わせてください。"
  change (Real.sqrt y.val) ^ 2 = y.val
  Hint "y の非負性を利用して等号を証明します。"
  Hint (hidden := true) "入力例：`exact Real.sq_sqrt y.property`。変数名は画面に合わせてください。"
  exact Real.sq_sqrt y.property


Conclusion "定義域の制限後も、終域のすべての元に到達できます。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 任意の非負実数 y を取ります。 Lean：`intro y`\n2. 現在のゴールに対応する証明操作を行う。 平方根の値と非負性をまとめ、部分型の元を証人に選びます。 Lean：`refine ⟨⟨Real.sqrt y.val, Real.sqrt_nonneg _⟩, ?_⟩`\n3. 結論を導く定理の前提を新たな目標とする。 部分型の等号を値の等号に帰着します。 Lean：`apply Subtype.ext`\n4. 定義上等しい具体的な式に読み替える。 写像の定義を展開します。 Lean：`change (Real.sqrt y.val) ^ 2 = y.val`\n5. 得られた証明を現在の結論に適用する。 y の非負性を利用して等号を証明します。 Lean：`exact Real.sq_sqrt y.property`"
