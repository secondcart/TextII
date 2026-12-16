import Game.Topics.OrderRelations

World "OrderRelations"
Level 39
Title "整除順序での上限は12"

Introduction "
順序を「割り切る」と定めると上界は公倍数です。最小上界を調べるには、すべての公倍数を割り切るかを確認します。

通常の大小ではなく整除関係における上限です。
"

/-- 整除順序での上限は12。 -/
Statement : TextII.SupIn TextII.dvdOrder TextII.B46 TextII.p12 := by
  Hint (strict := true) "上界性と最小性に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "12 が上界である条件を整除に変えます。"
  Hint (hidden := true) (strict := true) "入力例　`apply (TextII.upper46Iff TextII.p12).mpr`"
  apply (TextII.upper46Iff TextII.p12).mpr
  Hint (strict := true) "12 は自分自身を割り切ります。"
  Hint (hidden := true) (strict := true) "入力例　`decide`"
  decide
  Hint (strict := true) "任意の上界 u を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro u hu`"
  intro u hu
  Hint (strict := true) "上界の必要十分条件から12が {u} を割り切ります。"
  Hint (hidden := true) (strict := true) "入力例　`exact (TextII.upper46Iff {u}).mp {hu}`"
  exact (TextII.upper46Iff u).mp hu

NewDefinition TextII.p12
NewTheorem TextII.upper46Iff

Conclusion "
### 紙の証明
12 は 4 と 6 の両方で割り切れます。どの上界も 12 の倍数なので、整除順序において 12 はどの上界以下でもあります。よって 12 が最小上界です。
"
