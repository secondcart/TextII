import Game.Topics.Bijections

World "Bijections"
Level 29
Title "非負実数上の平方は単射"

Introduction "
第27問で残った問題を解消するため、入力も非負実数に限った `TextII.squareOnNonneg` を調べます。二つの平方が等しいとき、入力の非負性をどこで使えば元の値の等しさを示せるでしょうか。
"

/-- 非負実数上の平方は単射。 -/
Statement : Function.Injective TextII.squareOnNonneg := by
  Hint "非負実数の二つの入力と出力の等号を導入します。"
  Hint (hidden := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "出力の等式 {hab} の両辺から `Subtype.val` で実数の値を取り出しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hs : {a}.val ^ 2 = {b}.val ^ 2 := congrArg Subtype.val {hab}`"
  have hs : a.val ^ 2 = b.val ^ 2 := congrArg Subtype.val hab
  Hint (strict := true) "非負の数を二乗する前の値に戻すには、等式 {hs} の両辺にどの関数を作用させますか。"
  Hint (hidden := true) (strict := true) "入力例　`have hr := congrArg Real.sqrt {hs}`"
  have hr := congrArg Real.sqrt hs
  Hint "入力の非負性を使って平方根と平方を消します。"
  Hint (hidden := true) "入力例　`rw [Real.sqrt_sq {a}.property, Real.sqrt_sq {b}.property] at {hr}`"
  rw [Real.sqrt_sq a.property, Real.sqrt_sq b.property] at hr
  Hint "入力の部分型の等号を値の等号に帰着します。"
  Hint (hidden := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint "得られた値の等号を使います。"
  Hint (hidden := true) "入力例　`exact {hr}`"
  exact hr

NewDefinition TextII.squareOnNonneg
NewTheorem TextII.doubleIntInjective TextII.doubleIntNotSurjective TextII.squareToNonnegNotInjective TextII.squareToNonnegSurjective mul_nonneg

Conclusion "
### 証明を振り返る
非負の二数の平方が等しければ、両辺の非負の平方根から元の二数が等しいと分かります。定義域の制限で符号の曖昧さが消えました。
"
