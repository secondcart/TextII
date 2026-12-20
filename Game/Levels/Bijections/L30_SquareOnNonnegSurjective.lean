import Game.Topics.Bijections

World "Bijections"
Level 30
Title "非負実数上の平方は全射"

Introduction "
第28問で見つけた入力は、定義域を非負実数に狭めた後も使えますか。今度は入力の値と、それが新しい定義域に入る証明の両方が必要です。
"

/-- 非負実数上の平方は全射。 -/
Statement : Function.Surjective TextII.squareOnNonneg := by
  Hint "任意の非負実数 y を取ります。"
  Hint (hidden := true) "入力例　`intro y`"
  intro y
  Hint "二乗して `{y}.val` になる候補は何ですか。その値の非負性も一緒に示しましょう。"
  Hint (hidden := true) "入力例　`refine ⟨⟨Real.sqrt {y}.val, Real.sqrt_nonneg _⟩, ?_⟩`"
  refine ⟨⟨Real.sqrt y.val, Real.sqrt_nonneg _⟩, ?_⟩
  Hint "部分型の等号を値の等号に帰着します。"
  Hint (hidden := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint "{y} の非負性を利用して等号を証明します。"
  Hint (hidden := true) "入力例　`exact Real.sq_sqrt {y}.property`"
  exact Real.sq_sqrt y.property

Conclusion "
### 証明を振り返る
非負実数 y の非負の平方根は、制限後の定義域にも属します。その平方は y なので、すべての y に原像があります。
"
