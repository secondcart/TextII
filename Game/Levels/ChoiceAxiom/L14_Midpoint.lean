import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 14
Title "閉区間の中点を選ぶ"

Introduction "
両端 `a` と `b` が分かっている閉区間なら、中点を選ぶ規則は、区間が一点に縮んでも通用するでしょうか。

`Set.Icc a b` は両端を含む区間です。
"

/-- 閉区間の中点を選ぶ。 -/
Statement (a b : ℝ) (h : a ≤ b) : (a + b) / 2 ∈ Set.Icc a b := by
  Hint "閉区間への所属を下端と上端に関する二つの不等式に分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "中点が下端以上であることを、両端の大小関係から導きましょう。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith
  Hint "同じ仮定を使い、中点が上端以下であることを示します。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith

NewTheorem TextII.midpointMem
DisabledTheorem TextII.midpointMem

Conclusion "
### 証明を振り返る
`a ≤ b` から `a ≤ (a + b) / 2 ≤ b` が得られます。端点を指定した区間の族なら、どの区間にもこの式が使えます。選ぶ値を定めるのに選択公理は要りません。
"
