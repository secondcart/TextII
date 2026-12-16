import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 24
Title "商型：同値な代表元は等しい"

Introduction "modSetoid d は合同関係と同値性の証明をまとめた Setoid です。ModThree は法3の商型です。q3 は整数から商型の元を作ります。教科書の同値類の集合と Lean の商型は型としては異なります。"

/-- 商型：同値な代表元は等しい。表示された命題を証明してください。 -/
Statement : TextII.q3 1 = TextII.q3 4 := by
  Hint "q3 の定義を展開して代表元から作った商の元を表示します。"
  Hint (hidden := true) "入力例：`change Quotient.mk (TextII.modSetoid 3) 1 = Quotient.mk (TextII.modSetoid 3) 4`。変数名は画面に合わせてください。"
  change Quotient.mk (TextII.modSetoid 3) 1 = Quotient.mk (TextII.modSetoid 3) 4
  Hint "商型の等号を代表元の同値性へ帰着します。"
  Hint (hidden := true) "入力例：`apply Quotient.sound`。変数名は画面に合わせてください。"
  apply Quotient.sound
  Hint "Setoid の関係を合同関係に戻します。"
  Hint (hidden := true) "入力例：`change TextII.modRel 3 1 4`。変数名は画面に合わせてください。"
  change TextII.modRel 3 1 4
  Hint "1-4=3*(-1) の証人を選びます。"
  Hint (hidden := true) "入力例：`refine ⟨-1, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨-1, ?_⟩
  Hint "整数の等式を確認します。"
  Hint (hidden := true) "入力例：`norm_num`。変数名は画面に合わせてください。"
  norm_num

NewDefinition Setoid Quotient TextII.modSetoid TextII.ModThree TextII.q3
NewTheorem Quotient.sound

NewTheorem TextII.partitionRoundTrip

Conclusion "Quotient.sound は同値性から商型の等号を導きます。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 q3 の定義を展開して代表元から作った商の元を表示します。 Lean：`change Quotient.mk (TextII.modSetoid 3) 1 = Quotient.mk (TextII.modSetoid 3) 4`\n2. 結論を導く定理の前提を新たな目標とする。 商型の等号を代表元の同値性へ帰着します。 Lean：`apply Quotient.sound`\n3. 定義上等しい具体的な式に読み替える。 Setoid の関係を合同関係に戻します。 Lean：`change TextII.modRel 3 1 4`\n4. 現在のゴールに対応する証明操作を行う。 1-4=3*(-1) の証人を選びます。 Lean：`refine ⟨-1, ?_⟩`\n5. 具体的な数値を計算する。 整数の等式を確認します。 Lean：`norm_num`"
