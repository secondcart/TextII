import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 7
Title "合同関係は同値関係"

Introduction "
第4〜6問の結果を `Equivalence` にまとめます。第1問と同じく、対称性と推移性では `∀ {x y : ℤ}, …` のように波括弧で表示された変数も `intro` で受け取れます。
"

/-- 合同関係は同値関係。 -/
Statement (d : ℤ) : Equivalence (TextII.modRel d) := by
  Hint "`Equivalence` の三条件を分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "目標は `∀ (x : ℤ), TextII.modRel {d} x x` です。反射性の定理を適用します。"
  Hint (hidden := true) "入力例　`exact TextII.modRelRefl {d}`"
  exact TextII.modRelRefl d
  Hint "対称性のゴールに沿って二つの整数と、法 {d} で合同だという仮定を受け取ります。"
  Hint (hidden := true) "入力例　`intro m n hmn`"
  intro m n hmn
  Hint "第5問の定理に法 {d} と二つの整数、合同の証明を渡しましょう。"
  Hint (hidden := true) "入力例　`exact TextII.modRelSymm {d} {m} {n} {hmn}`"
  exact TextII.modRelSymm d m n hmn
  Hint "推移性のゴールです。三つの整数と二つの合同を仮定します。"
  Hint (hidden := true) "入力例　`intro m n p hmn hnp`"
  intro m n p hmn hnp
  Hint "第6問の定理で、{n} を介して両端の合同を導きましょう。"
  Hint (hidden := true) "入力例　`exact TextII.modRelTrans {d} {m} {n} {p} {hmn} {hnp}`"
  exact TextII.modRelTrans d m n p hmn hnp

NewTheorem TextII.modRelRefl TextII.modRelSymm TextII.modRelTrans

Conclusion "
### 紙の証明
自分自身との差には 0、向きを変えた差には −k、二つをつないだ差には k+l が使えます。この三つの事実がそろったので、固定した d に対する合同は同値関係です。
"
