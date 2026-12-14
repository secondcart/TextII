import Game.Topics.Bijections

World "Bijections"
Level 30
Title "補充：非負実数上の平方は全射"

Introduction "今度は入力も部分型です。平方根が非負である証明も必要です。"

/-- 補充：非負実数上の平方は全射。 -/
Statement : Function.Surjective TextII.squareOnNonneg := by
  Hint "任意の非負実数 y を取ります。"
  intro y
  Hint "平方根の値と非負性をまとめ、部分型の元を証人に選びます。"
  refine ⟨⟨Real.sqrt y.val, Real.sqrt_nonneg _⟩, ?_⟩
  Hint "部分型の等号を値の等号に帰着します。"
  apply Subtype.ext
  Hint "写像の定義を展開します。"
  change (Real.sqrt y.val) ^ 2 = y.val
  Hint "y の非負性を利用して等号を証明します。"
  exact Real.sq_sqrt y.property


Conclusion "定義域の制限後も、終域のすべての元に到達できます。"
