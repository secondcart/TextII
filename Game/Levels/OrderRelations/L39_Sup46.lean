import Game.Topics.OrderRelations

World "OrderRelations"
Level 39
Title "演習12.5-B：整除順序での上限は12"

Introduction "通常の大小ではなく整除関係における上限です。"

/-- 演習12.5-B：整除順序での上限は12。表示された命題を証明してください。 -/
Statement : TextII.SupIn TextII.dvdOrder TextII.B46 TextII.p12 := by
  Hint "上界性と最小性に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "12 が上界である条件を整除に変えます。"
  Hint (hidden := true) "入力例：`apply (TextII.upper46Iff TextII.p12).mpr`。変数名は画面に合わせてください。"
  apply (TextII.upper46Iff TextII.p12).mpr
  Hint "p12 の値は 12 です。"
  Hint (hidden := true) "入力例：`change (12 : ℕ) ∣ 12`。変数名は画面に合わせてください。"
  change (12 : ℕ) ∣ 12
  Hint "12 は自分自身を割り切ります。"
  Hint (hidden := true) "入力例：`decide`。変数名は画面に合わせてください。"
  decide
  Hint "任意の上界 u を取ります。"
  Hint (hidden := true) "入力例：`intro u hu`。変数名は画面に合わせてください。"
  intro u hu
  Hint "上界の必要十分条件から12が u を割り切ります。"
  Hint (hidden := true) "入力例：`exact (TextII.upper46Iff u).mp hu`。変数名は画面に合わせてください。"
  exact (TextII.upper46Iff u).mp hu

NewDefinition TextII.p12
NewTheorem TextII.upper46Iff

Conclusion "最小公倍数は整除関係での上限です。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 上界性と最小性に分けます。 Lean：`constructor`\n2. 結論を導く定理の前提を新たな目標とする。 12 が上界である条件を整除に変えます。 Lean：`apply (TextII.upper46Iff TextII.p12).mpr`\n3. 定義上等しい具体的な式に読み替える。 p12 の値は 12 です。 Lean：`change (12 : ℕ) ∣ 12`\n4. 決定可能な命題を計算で確認する。 12 は自分自身を割り切ります。 Lean：`decide`\n5. 仮定を置くか、任意の対象を固定する。 任意の上界 u を取ります。 Lean：`intro u hu`\n6. 得られた証明を現在の結論に適用する。 上界の必要十分条件から12が u を割り切ります。 Lean：`exact (TextII.upper46Iff u).mp hu`"
