import Game.Topics.Bijections

World "Bijections"
Level 28
Title "終域を変えると全射"

Introduction "
平方写像について定義域と終域を別々に変えます。負の出力を除くことと、符号だけ違う二つの入力を除くことの効果を比べます。

終域の元 y は値 y.val と非負性 y.property を備えています。
"

/-- 終域を変えると全射。 -/
Statement : Function.Surjective TextII.squareToNonneg := by
  Hint (strict := true) "非負実数という部分型の任意の元 y を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro y`"
  intro y
  Hint (strict := true) "出力の値の平方根を入力の証人として選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨Real.sqrt {y}.val, ?_⟩`"
  refine ⟨Real.sqrt y.val, ?_⟩
  Hint (strict := true) "部分型の等号を値の等号に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint (strict := true) "{y}.property が非負性を保証するので平方根の定理を使えます。"
  Hint (hidden := true) (strict := true) "入力例　`exact Real.sq_sqrt {y}.property`"
  exact Real.sq_sqrt y.property

Conclusion "
### 紙の証明
非負の実数 y を任意に取ります。√y を入力すれば、その平方は y です。非負の実数を表す部分型では値の一致から元の一致が従うため、全射です。
"
