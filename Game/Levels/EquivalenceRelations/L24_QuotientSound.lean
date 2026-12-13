import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 24
Title "商型：同値な代表元は等しい"

Introduction "modSetoid d は合同関係と同値性の証明をまとめた Setoid です。ModThree は法3の商型です。q3 は整数から商型の元を作ります。教科書の同値類の集合と Lean の商型は型としては異なります。"

/-- 商型：同値な代表元は等しい。表示された命題を証明してください。 -/
Statement : TextII.q3 1 = TextII.q3 4 := by
  Hint "q3 の定義を展開して代表元から作った商の元を表示します。"
  change Quotient.mk (TextII.modSetoid 3) 1 = Quotient.mk (TextII.modSetoid 3) 4
  Hint "商型の等号を代表元の同値性へ帰着します。"
  apply Quotient.sound
  Hint "Setoid の関係を合同関係に戻します。"
  change TextII.modRel 3 1 4
  Hint "1-4=3*(-1) の証人を選びます。"
  refine ⟨-1, ?_⟩
  Hint "整数の等式を確認します。"
  norm_num

NewDefinition Setoid Quotient TextII.modSetoid TextII.ModThree TextII.q3
NewTheorem Quotient.sound

NewTheorem TextII.partitionRoundTrip

Conclusion "Quotient.sound は同値性から商型の等号を導きます。"
