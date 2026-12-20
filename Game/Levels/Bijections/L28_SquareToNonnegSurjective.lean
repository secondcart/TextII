import Game.Topics.Bijections

World "Bijections"
Level 28
Title "終域を変えると全射"

Introduction "
第8問の反例は、新しい終域の元でしょうか。今度は `y : TextII.NonnegReal` が指定されます。`y.val` が表す値と `y.property` が保証する条件を区別して、対応する入力を探しましょう。
"

/-- 終域を変えると全射。 -/
Statement : Function.Surjective TextII.squareToNonneg := by
  Hint "非負実数という部分型の任意の元 y を取ります。"
  Hint (hidden := true) "入力例　`intro y`"
  intro y
  Hint "二乗して `{y}.val` になる実数を一つ挙げられますか。"
  Hint (hidden := true) "入力例　`refine ⟨Real.sqrt {y}.val, ?_⟩`"
  refine ⟨Real.sqrt y.val, ?_⟩
  Hint "部分型の等号を値の等号に帰着します。"
  Hint (hidden := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint "`{y}.property` が非負性を保証するので平方根の定理を使えます。"
  Hint (hidden := true) "入力例　`exact Real.sq_sqrt {y}.property`"
  exact Real.sq_sqrt y.property

Conclusion "
### 紙の証明
非負の実数 y を任意に取ります。√y を入力すれば、その平方は y です。非負の実数を表す部分型では値の一致から元の一致が従うため、全射です。
"
