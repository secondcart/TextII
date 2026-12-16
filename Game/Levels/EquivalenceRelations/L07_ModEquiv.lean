import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 7
Title "合同関係は同値関係"

Introduction "任意の法について証明した三つの性質をまとめます。d=0 の場合も等号に対応する同値関係です。"

/-- 合同関係は同値関係。表示された命題を証明してください。 -/
Statement (d : ℤ) : Equivalence (TextII.modRel d) := by
  Hint "Equivalence の三条件を分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "反射性の定理を適用します。"
  Hint (hidden := true) "入力例：`exact TextII.modRelRefl d`。変数名は画面に合わせてください。"
  exact TextII.modRelRefl d
  Hint "対称性の定理を適用します。"
  Hint (hidden := true) "入力例：`exact fun \\{m n} hmn => TextII.modRelSymm d m n hmn`。変数名は画面に合わせてください。"
  exact fun {m n} hmn => TextII.modRelSymm d m n hmn
  Hint "推移性の定理を適用します。"
  Hint (hidden := true) "入力例：`exact fun \\{m n p} hmn hnp => TextII.modRelTrans d m n p hmn hnp`。変数名は画面に合わせてください。"
  exact fun {m n p} hmn hnp => TextII.modRelTrans d m n p hmn hnp

NewTheorem TextII.modRelRefl TextII.modRelSymm TextII.modRelTrans

Conclusion "法3と法4の双方に同じ定理を利用できます。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 Equivalence の三条件を分けます。 Lean：`constructor`\n2. 得られた証明を現在の結論に適用する。 反射性の定理を適用します。 Lean：`exact TextII.modRelRefl d`\n3. 得られた証明を現在の結論に適用する。 対称性の定理を適用します。 Lean：`exact fun {m n} hmn => TextII.modRelSymm d m n hmn`\n4. 得られた証明を現在の結論に適用する。 推移性の定理を適用します。 Lean：`exact fun {m n p} hmn hnp => TextII.modRelTrans d m n p hmn hnp`"
