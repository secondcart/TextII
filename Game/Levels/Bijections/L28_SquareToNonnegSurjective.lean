import Game.Topics.Bijections

World "Bijections"
Level 28
Title "演習14.4(2)-B：終域を変えると全射"

Introduction "終域の元 y は値 y.val と非負性 y.property を備えています。"

/-- 演習14.4(2)-B：終域を変えると全射。 -/
Statement : Function.Surjective TextII.squareToNonneg := by
  Hint "非負実数という部分型の任意の元 y を取ります。"
  intro y
  Hint "出力の値の平方根を入力の証人として選びます。"
  refine ⟨Real.sqrt y.val, ?_⟩
  Hint "部分型の等号を値の等号に帰着します。"
  apply Subtype.ext
  Hint "写像の定義を展開します。"
  change (Real.sqrt y.val) ^ 2 = y.val
  Hint "y.property が非負性を保証するので平方根の定理を使えます。"
  exact Real.sq_sqrt y.property


Conclusion "この写像は全射ですが非単射です。"
