import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 32
Title "正の自然数と正の偶数の全単射"

Introduction "
正の自然数を 2 倍すると正の偶数が並びます。どの集合を終域に取るとこの対応が全単射になるでしょうか。

前二問の単射性と全射性を組み合わせます。
"

/-- 正の自然数と正の偶数の全単射。 -/
Statement : Function.Bijective TextII.doubleToEvens := by
  Hint (strict := true) "二つの性質に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "目標は `Function.Injective TextII.doubleToEvens` です。単射性を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.doubleEvensInjective`"
  exact TextII.doubleEvensInjective
  Hint (strict := true) "目標は `Function.Surjective TextII.doubleToEvens` です。全射性を利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.doubleEvensSurjective`"
  exact TextII.doubleEvensSurjective

NewTheorem TextII.doubleEvensSurjective

Conclusion "
### 証明を振り返る
2 倍と半分にする操作が互いを打ち消します。正の偶数だけを集めても、正の自然数全体と一対一に対応できます。
"
