import Game.Topics.OrderRelations

World "OrderRelations"
Level 5
Title "正の自然数の整除は半順序"

Introduction "三つの性質を組み合わせます。"

/-- 正の自然数の整除は半順序。表示された命題を証明してください。 -/
Statement : TextII.IsPartialRel TextII.dvdOrder := by
  Hint "反射性と残りの条件に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "直前までに証明した反射性を使います。"
  Hint (hidden := true) "入力例：`exact TextII.dvdOrderRefl`。変数名は画面に合わせてください。"
  exact TextII.dvdOrderRefl
  Hint "反対称性と推移性を分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "反対称性を再利用します。"
  Hint (hidden := true) "入力例：`exact TextII.dvdOrderAnti`。変数名は画面に合わせてください。"
  exact TextII.dvdOrderAnti
  Hint "推移性を再利用します。"
  Hint (hidden := true) "入力例：`exact TextII.dvdOrderTrans`。変数名は画面に合わせてください。"
  exact TextII.dvdOrderTrans

NewTheorem TextII.dvdOrderTrans

Conclusion "整除関係を半順序として利用できるようになりました。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 反射性と残りの条件に分けます。 Lean：`constructor`\n2. 得られた証明を現在の結論に適用する。 直前までに証明した反射性を使います。 Lean：`exact TextII.dvdOrderRefl`\n3. 結論を構成する条件を個別に示す。 反対称性と推移性を分けます。 Lean：`constructor`\n4. 得られた証明を現在の結論に適用する。 反対称性を再利用します。 Lean：`exact TextII.dvdOrderAnti`\n5. 得られた証明を現在の結論に適用する。 推移性を再利用します。 Lean：`exact TextII.dvdOrderTrans`"
