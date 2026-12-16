import Game.Topics.OrderRelations

World "OrderRelations"
Level 2
Title "正の自然数の整除：反射性"

Introduction "
半順序の三条件は反射性、反対称性、推移性です。整除では符号が違う反例を避けるために正の自然数を使います。

自然数は正の自然数です。第4回で定義した PosNat を使用します。
"

/-- 正の自然数の整除：反射性。 -/
Statement : TextII.RelRefl TextII.dvdOrder := by
  Hint (strict := true) "任意の正の自然数 a を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro a`"
  intro a
  Hint (strict := true) "商として 1 を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨1, ?_⟩`"
  refine ⟨1, ?_⟩
  Hint (strict := true) "{a} の値がその値の 1 倍であることを示します。"
  Hint (hidden := true) (strict := true) "入力例　`ring`"
  ring

NewDefinition TextII.dvdOrder
NewTheorem TextII.subsetPartial

Conclusion "
### 証明を振り返る
正の自然数 a はそれ自身の 1 倍です。台集合を正の自然数に制限しても、同じ商 1 が反射性の証人になります。
"
