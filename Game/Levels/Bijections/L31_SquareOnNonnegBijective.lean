import Game.Topics.Bijections

World "Bijections"
Level 31
Title "非負実数上の平方は全単射"

Introduction "
第29・30問を合わせると、非負実数を一つ決めたとき、それを二乗の結果として与える非負実数は何個あるでしょうか。第9問と同じように二つの性質をまとめます。
"

/-- 非負実数上の平方は全単射。 -/
Statement : Function.Bijective TextII.squareOnNonneg := by
  Hint "単射性と全射性に分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "既に証明した単射性を使います。"
  Hint (hidden := true) "入力例　`exact TextII.squareOnNonnegInjective`"
  exact TextII.squareOnNonnegInjective
  Hint "既に証明した全射性を使います。"
  Hint (hidden := true) "入力例　`exact TextII.squareOnNonnegSurjective`"
  exact TextII.squareOnNonnegSurjective

NewTheorem TextII.squareOnNonnegInjective TextII.squareOnNonnegSurjective

Conclusion "
### 証明を振り返る
定義域と終域の両方を非負実数にそろえると、どの値にも非負の平方根がちょうど一つあります。これが平方写像の全単射性です。

### 紙で考える課題

平方写像の定義域と終域をそれぞれ ℝ または [0, ∞) にした四通りについて、単射か、全射かを表にしてください。入力を制限すると何が変わり、出力の行き先を制限すると何が変わるでしょうか。
"
