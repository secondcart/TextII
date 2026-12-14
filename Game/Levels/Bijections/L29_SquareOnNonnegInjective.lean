import Game.Topics.Bijections

World "Bijections"
Level 29
Title "補充：非負実数上の平方は単射"

Introduction "定義域と終域の両方を非負実数にした squareOnNonneg を考えます。"

/-- 補充：非負実数上の平方は単射。 -/
Statement : Function.Injective TextII.squareOnNonneg := by
  Hint "非負実数の二つの入力と出力の等号を導入します。"
  intro a b hab
  Hint "出力の部分型から値の等号を取り出します。"
  have hs : a.val ^ 2 = b.val ^ 2 := congrArg Subtype.val hab
  Hint "等号の両辺に平方根を適用します。"
  have hr := congrArg Real.sqrt hs
  Hint "入力の非負性を使って平方根と平方を消します。"
  rw [Real.sqrt_sq a.property, Real.sqrt_sq b.property] at hr
  Hint "入力の部分型の等号を値の等号に帰着します。"
  apply Subtype.ext
  Hint "得られた値の等号を使います。"
  exact hr

NewDefinition TextII.squareOnNonneg
NewTheorem TextII.doubleIntInjective TextII.doubleIntNotSurjective TextII.squareToNonnegNotInjective TextII.squareToNonnegSurjective

Conclusion "入力を非負に制限したことが単射性の証明に必要です。"
