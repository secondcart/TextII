import Game.Topics.Bijections

World "Bijections"
Level 31
Title "補充：非負実数上の平方は全単射"

Introduction "
平方写像について定義域と終域を別々に変えます。負の出力を除くことと、符号だけ違う二つの入力を除くことの効果を比べます。

二つの性質を組み合わせて、非負実数上の平方写像が全単射であることを示します。
"

/-- 補充：非負実数上の平方は全単射。 -/
Statement : Function.Bijective TextII.squareOnNonneg := by
  Hint (strict := true) "単射性と全射性に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "既に証明した単射性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.squareOnNonnegInjective`"
  exact TextII.squareOnNonnegInjective
  Hint (strict := true) "既に証明した全射性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.squareOnNonnegSurjective`"
  exact TextII.squareOnNonnegSurjective

NewTheorem TextII.squareOnNonnegInjective TextII.squareOnNonnegSurjective

Conclusion "
### 証明を振り返る
定義域と終域の両方を非負実数にそろえると、どの値にも非負の平方根がちょうど一つあります。これが平方写像の全単射性です。
"
