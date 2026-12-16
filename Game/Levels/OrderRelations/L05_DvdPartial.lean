import Game.Topics.OrderRelations

World "OrderRelations"
Level 5
Title "正の自然数の整除は半順序"

Introduction "
半順序の三条件は反射性、反対称性、推移性です。整除では符号が違う反例を避けるために正の自然数を使います。

三つの性質を組み合わせます。
"

/-- 正の自然数の整除は半順序。 -/
Statement : TextII.IsPartialRel TextII.dvdOrder := by
  Hint (strict := true) "反射性と残りの条件に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "直前までに証明した反射性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.dvdOrderRefl`"
  exact TextII.dvdOrderRefl
  Hint (strict := true) "反対称性と推移性を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "目標は `TextII.RelAntisymm TextII.dvdOrder` です。反対称性を再利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.dvdOrderAnti`"
  exact TextII.dvdOrderAnti
  Hint (strict := true) "目標は `TextII.RelTrans TextII.dvdOrder` です。推移性を再利用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.dvdOrderTrans`"
  exact TextII.dvdOrderTrans

NewTheorem TextII.dvdOrderTrans

Conclusion "
### 証明を振り返る
整除の反射性と推移性に、正の自然数に制限して得た反対称性を加えると半順序になります。整数で生じた符号の反例はここでは起こりません。
"
