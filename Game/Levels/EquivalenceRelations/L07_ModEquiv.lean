import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 7
Title "合同関係は同値関係"

Introduction "
固定した d に対し、合同を同値関係としてまとめます。`Equivalence` は反射性・対称性・推移性をこの順で受け取ります。
"

/-- 合同関係は同値関係。 -/
Statement (d : ℤ) : Equivalence (TextII.modRel d) := by
  Hint (strict := true) "Equivalence の三条件を分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "目標は `∀ (x : ℤ), TextII.modRel {d} x x` です。反射性の定理を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.modRelRefl {d}`"
  exact TextII.modRelRefl d
  Hint (strict := true) "対称性の定理を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact fun \{m n} hmn => TextII.modRelSymm {d} m n hmn`"
  exact fun {m n} hmn => TextII.modRelSymm d m n hmn
  Hint (strict := true) "推移性の定理を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact fun \{m n p} hmn hnp => TextII.modRelTrans {d} m n p hmn hnp`"
  exact fun {m n p} hmn hnp => TextII.modRelTrans d m n p hmn hnp

NewTheorem TextII.modRelRefl TextII.modRelSymm TextII.modRelTrans

Conclusion "
### 紙の証明
自分自身との差には 0、向きを変えた差には −k、二つをつないだ差には k+l が使えます。この三つの事実がそろったので、固定した d に対する合同は同値関係です。
"
