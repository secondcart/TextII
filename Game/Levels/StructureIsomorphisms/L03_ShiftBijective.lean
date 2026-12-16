import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 3
Title "全単射の情報を取り出す"

Introduction "
全単射を一つ固定し、加法や順序と両立するかを個別に調べます。同じ写像でも、保存したい構造によって結果は変わります。

Equiv は写像・逆写像・二つの逆写像の性質をまとめた型です。
"

/-- 全単射の情報を取り出す。 -/
Statement : Function.Bijective TextII.shiftEquiv := by
  Hint (strict := true) "Equiv から単射性と全射性を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "目標は `Function.Injective ⇑TextII.shiftEquiv` です。単射性です。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.shiftEquiv.injective`"
  exact TextII.shiftEquiv.injective
  Hint (strict := true) "目標は `Function.Surjective ⇑TextII.shiftEquiv` です。全射性です。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.shiftEquiv.surjective`"
  exact TextII.shiftEquiv.surjective

NewDefinition TextII.shiftEquiv
NewTheorem TextII.shiftRightInv

Conclusion "
### 証明を振り返る
逆方向の対応まで備えた全単射から、順方向が単射かつ全射という情報を取り出せます。同じ対応を写像として利用できるわけです。
"
