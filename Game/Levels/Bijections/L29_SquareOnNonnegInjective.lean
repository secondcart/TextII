import Game.Topics.Bijections

World "Bijections"
Level 29
Title "補充：非負実数上の平方は単射"

Introduction "
平方写像について定義域と終域を別々に変えます。負の出力を除くことと、符号だけ違う二つの入力を除くことの効果を比べます。

定義域と終域の両方を非負実数にした squareOnNonneg を考えます。
"

/-- 補充：非負実数上の平方は単射。 -/
Statement : Function.Injective TextII.squareOnNonneg := by
  Hint (strict := true) "非負実数の二つの入力と出力の等号を導入します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "出力の部分型から値の等号を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`have hs : {a}.val ^ 2 = {b}.val ^ 2 := congrArg Subtype.val {hab}`"
  have hs : a.val ^ 2 = b.val ^ 2 := congrArg Subtype.val hab
  Hint (strict := true) "等号の両辺に平方根を適用します。途中で使う `√(↑{a} ^ 2) = √(↑{b} ^ 2)` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hr := congrArg Real.sqrt {hs}`"
  have hr := congrArg Real.sqrt hs
  Hint (strict := true) "入力の非負性を使って平方根と平方を消します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [Real.sqrt_sq {a}.property, Real.sqrt_sq {b}.property] at {hr}`"
  rw [Real.sqrt_sq a.property, Real.sqrt_sq b.property] at hr
  Hint (strict := true) "入力の部分型の等号を値の等号に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint (strict := true) "得られた値の等号を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hr}`"
  exact hr

NewDefinition TextII.squareOnNonneg
NewTheorem TextII.doubleIntInjective TextII.doubleIntNotSurjective TextII.squareToNonnegNotInjective TextII.squareToNonnegSurjective mul_nonneg

Conclusion "
### 証明を振り返る
非負の二数の平方が等しければ、両辺の非負の平方根から元の二数が等しいと分かります。定義域の制限で符号の曖昧さが消えました。
"
