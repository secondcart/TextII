import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 7
Title "合同関係は同値関係"

Introduction "任意の法について証明した三つの性質をまとめます。d=0 の場合も等号に対応する同値関係です。"

/-- 合同関係は同値関係。表示された命題を証明してください。 -/
Statement (d : ℤ) : Equivalence (TextII.modRel d) := by
  Hint "Equivalence の三条件を分けます。"
  constructor
  Hint "反射性の定理を適用します。"
  exact TextII.modRelRefl d
  Hint "対称性の定理を適用します。"
  exact fun {m n} hmn => TextII.modRelSymm d m n hmn
  Hint "推移性の定理を適用します。"
  exact fun {m n p} hmn hnp => TextII.modRelTrans d m n p hmn hnp

NewTheorem TextII.modRelRefl TextII.modRelSymm TextII.modRelTrans

Conclusion "法3と法4の双方に同じ定理を利用できます。"
