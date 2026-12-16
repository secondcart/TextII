import Game.Topics.Bijections

World "Bijections"
Level 29
Title "補充：非負実数上の平方は単射"

Introduction "定義域と終域の両方を非負実数にした squareOnNonneg を考えます。"

/-- 補充：非負実数上の平方は単射。 -/
Statement : Function.Injective TextII.squareOnNonneg := by
  Hint "非負実数の二つの入力と出力の等号を導入します。"
  Hint (hidden := true) "入力例：`intro a b hab`。変数名は画面に合わせてください。"
  intro a b hab
  Hint (strict := true) "出力の部分型から値の等号を取り出します。"
  Hint (hidden := true) "入力例：`have hs : a.val ^ 2 = b.val ^ 2 := congrArg Subtype.val hab`。変数名は画面に合わせてください。"
  have hs : a.val ^ 2 = b.val ^ 2 := congrArg Subtype.val hab
  Hint (strict := true) "等号の両辺に平方根を適用します。"
  Hint (hidden := true) "入力例：`have hr := congrArg Real.sqrt hs`。変数名は画面に合わせてください。"
  have hr := congrArg Real.sqrt hs
  Hint "入力の非負性を使って平方根と平方を消します。"
  Hint (hidden := true) "入力例：`rw [Real.sqrt_sq a.property, Real.sqrt_sq b.property] at hr`。変数名は画面に合わせてください。"
  rw [Real.sqrt_sq a.property, Real.sqrt_sq b.property] at hr
  Hint "入力の部分型の等号を値の等号に帰着します。"
  Hint (hidden := true) "入力例：`apply Subtype.ext`。変数名は画面に合わせてください。"
  apply Subtype.ext
  Hint "得られた値の等号を使います。"
  Hint (hidden := true) "入力例：`exact hr`。変数名は画面に合わせてください。"
  exact hr

NewDefinition TextII.squareOnNonneg
NewTheorem TextII.doubleIntInjective TextII.doubleIntNotSurjective TextII.squareToNonnegNotInjective TextII.squareToNonnegSurjective

Conclusion "入力を非負に制限したことが単射性の証明に必要です。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 非負実数の二つの入力と出力の等号を導入します。 Lean：`intro a b hab`\n2. 後で利用する中間結果を証明する。 出力の部分型から値の等号を取り出します。 Lean：`have hs : a.val ^ 2 = b.val ^ 2 := congrArg Subtype.val hab`\n3. 後で利用する中間結果を証明する。 等号の両辺に平方根を適用します。 Lean：`have hr := congrArg Real.sqrt hs`\n4. 等式または同値を用いて書き換える。 入力の非負性を使って平方根と平方を消します。 Lean：`rw [Real.sqrt_sq a.property, Real.sqrt_sq b.property] at hr`\n5. 結論を導く定理の前提を新たな目標とする。 入力の部分型の等号を値の等号に帰着します。 Lean：`apply Subtype.ext`\n6. 得られた証明を現在の結論に適用する。 得られた値の等号を使います。 Lean：`exact hr`"
