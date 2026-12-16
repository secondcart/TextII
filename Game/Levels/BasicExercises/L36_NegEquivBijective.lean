import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 36
Title "符号反転は全単射"

Introduction "
符号を反転すると、もう一度反転して元に戻せます。加法と順序については各々の定義に従って保存されるかを調べてください。

一つ前の問題の逆写像の性質で構成した Equiv を利用します。
"

/-- 符号反転は全単射。 -/
Statement : Function.Bijective TextII.negEquiv := by
  Hint (strict := true) "単射性と全射性を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "目標は `Function.Injective ⇑TextII.negEquiv` です。単射性です。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.negEquiv.injective`"
  exact TextII.negEquiv.injective
  Hint (strict := true) "目標は `Function.Surjective ⇑TextII.negEquiv` です。全射性です。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.negEquiv.surjective`"
  exact TextII.negEquiv.surjective

NewDefinition TextII.negEquiv
NewTheorem TextII.negInv

Conclusion "
### 紙の証明
符号反転を二度行うと元の整数に戻る。したがって符号反転自身が左逆写像でも右逆写像でもあり、単射性と全射性の両方が成立する。
"
