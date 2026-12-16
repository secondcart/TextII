import Game.Topics.Relations

World "Relations"
Level 29
Title "総仕上げ：三つの性質を組み合わせる"

Introduction "演習10.2で証明した三つの定理を再利用します。この三つの性質を備えた関係を、次回は同値関係として学びます。"

/-- 総仕上げ：三つの性質を組み合わせる。表示された命題を証明してください。 -/
Statement : TextII.RelRefl TextII.evenDiff ∧ TextII.RelSymm TextII.evenDiff ∧ TextII.RelTrans TextII.evenDiff := by
  Hint "まず反射性と残りの二条件に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "演習10.2(1) の定理を再利用します。"
  Hint (hidden := true) "入力例：`exact TextII.evenDiffRefl`。変数名は画面に合わせてください。"
  exact TextII.evenDiffRefl
  Hint "対称性と推移性を分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "演習10.2(2) の定理を再利用します。"
  Hint (hidden := true) "入力例：`exact TextII.evenDiffSymm`。変数名は画面に合わせてください。"
  exact TextII.evenDiffSymm
  Hint "演習10.2(4) の定理を再利用します。"
  Hint (hidden := true) "入力例：`exact TextII.evenDiffTrans`。変数名は画面に合わせてください。"
  exact TextII.evenDiffTrans


Conclusion "関係そのものの性質を証明できました。次回は同値関係と商集合です。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 まず反射性と残りの二条件に分けます。 Lean：`constructor`\n2. 得られた証明を現在の結論に適用する。 演習10.2(1) の定理を再利用します。 Lean：`exact TextII.evenDiffRefl`\n3. 結論を構成する条件を個別に示す。 対称性と推移性を分けます。 Lean：`constructor`\n4. 得られた証明を現在の結論に適用する。 演習10.2(2) の定理を再利用します。 Lean：`exact TextII.evenDiffSymm`\n5. 得られた証明を現在の結論に適用する。 演習10.2(4) の定理を再利用します。 Lean：`exact TextII.evenDiffTrans`"
