import Game.Topics.OrderRelations

World "OrderRelations"
Level 39
Title "演習12.5-B：整除順序での上限は12"

Introduction "通常の大小ではなく整除関係における上限です。"

/-- 演習12.5-B：整除順序での上限は12。表示された命題を証明してください。 -/
Statement : TextII.SupIn TextII.dvdOrder TextII.B46 TextII.p12 := by
  Hint "上界性と最小性に分けます。"
  constructor
  Hint "12 が上界である条件を整除に変えます。"
  apply (TextII.upper46Iff TextII.p12).mpr
  Hint "p12 の値は 12 です。"
  change (12 : ℕ) ∣ 12
  Hint "12 は自分自身を割り切ります。"
  decide
  Hint "任意の上界 u を取ります。"
  intro u hu
  Hint "上界の必要十分条件から12が u を割り切ります。"
  exact (TextII.upper46Iff u).mp hu

NewDefinition TextII.p12
NewTheorem TextII.upper46Iff

Conclusion "最小公倍数は整除関係での上限です。"
