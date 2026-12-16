import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 24
Title "商型：同値な代表元は等しい"

Introduction "
`q3` は整数を法 3 の商型に送る写像です。`Quotient.sound` を使うと、商型の等号を代表元の合同に帰着できます。
"

/-- 商型：同値な代表元は等しい。 -/
Statement : TextII.q3 1 = TextII.q3 4 := by
  Hint (strict := true) "q3 の定義を展開して代表元から作った商の元を表示します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.q3`"
  unfold TextII.q3
  Hint (strict := true) "商型の等号を代表元の同値性へ帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Quotient.sound`"
  apply Quotient.sound
  Hint (strict := true) "Setoid の関係を合同関係に戻します。"
  Hint (hidden := true) (strict := true) "入力例　`change TextII.modRel 3 1 4`"
  change TextII.modRel 3 1 4
  Hint (strict := true) "1-4=3*(-1) の証人を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨-1, ?_⟩`"
  refine ⟨-1, ?_⟩
  Hint (strict := true) "整数の等式を確認します。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num`"
  norm_num

NewDefinition Setoid Quotient TextII.modSetoid TextII.ModThree TextII.q3
NewTheorem Quotient.sound TextII.partitionRoundTrip

Conclusion "
### 紙の証明
1−4 = 3×(−1) なので 1 と 4 は法 3 で合同です。よって商型の元としては一致します。代表元として選んだ整数そのものは異なっています。
"
