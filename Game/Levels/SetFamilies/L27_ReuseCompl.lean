import Game.Topics.SetFamilies

World "SetFamilies"
Level 27
Title "補充演習：共通部分の定理とDe Morganを再利用する"

Introduction "例8.1前半と定理8.2の第二式を組み合わせます。左辺を共通部分の補集合に書き換え、その共通部分が {0} であることを使います。"

/-- 補充演習：共通部分の定理とDe Morganを再利用する。表示された命題を証明してください。 -/
Statement : (⋃ n, (TextII.centeredOpen n)ᶜ) = ({0} : Set ℝ)ᶜ := by
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [← TextII.complIInter TextII.centeredOpen]` で補集合の和集合を共通部分の補集合に戻します。"
  rw [← TextII.complIInter TextII.centeredOpen]
  Hint "等式または同値を用いて書き換える。"
  Hint (hidden := true) "`rw [TextII.centeredOpenInter]` で共通部分を 0 だけからなる一点集合に置き換えます。"
  rw [TextII.centeredOpenInter]

Conclusion "証明済みの定理を組み合わせると、和集合は0以外の実数全体と分かります。\n\n### 証明の流れとLeanの対応\n1. 等式または同値を用いて書き換える。 Lean：`rw [← TextII.complIInter TextII.centeredOpen]`\n2. 等式または同値を用いて書き換える。 Lean：`rw [TextII.centeredOpenInter]`"
