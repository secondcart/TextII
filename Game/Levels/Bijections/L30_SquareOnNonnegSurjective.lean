import Game.Topics.Bijections

World "Bijections"
Level 30
Title "補充：非負実数上の平方は全射"

Introduction "
平方写像について定義域と終域を別々に変えます。負の出力を除くことと、符号だけ違う二つの入力を除くことの効果を比べます。

今度は入力も部分型です。平方根が非負である証明も必要です。
"

/-- 補充：非負実数上の平方は全射。 -/
Statement : Function.Surjective TextII.squareOnNonneg := by
  Hint (strict := true) "任意の非負実数 y を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro y`"
  intro y
  Hint (strict := true) "平方根の値と非負性をまとめ、部分型の元を証人に選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨⟨Real.sqrt {y}.val, Real.sqrt_nonneg _⟩, ?_⟩`"
  refine ⟨⟨Real.sqrt y.val, Real.sqrt_nonneg _⟩, ?_⟩
  Hint (strict := true) "部分型の等号を値の等号に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint (strict := true) "{y} の非負性を利用して等号を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Real.sq_sqrt {y}.property`"
  exact Real.sq_sqrt y.property

Conclusion "
### 証明を振り返る
非負実数 y の非負の平方根は、制限後の定義域にも属します。その平方は y なので、すべての y に原像があります。
"
