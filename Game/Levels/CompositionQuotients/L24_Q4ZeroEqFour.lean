import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 24
Title "反例の準備：法4で0と4は同値"

Introduction "法4では 0 - 4 = 4 × (-1) です。"

/-- 反例の準備：法4で0と4は同値。 -/
Statement : TextII.qmod 4 0 = TextII.qmod 4 4 := by
  Hint "同値性の証明に帰着します。"
  Hint (hidden := true) "入力例：`apply Quotient.sound`。変数名は画面に合わせてください。"
  apply Quotient.sound
  Hint "合同関係を明示します。"
  Hint (hidden := true) "入力例：`change TextII.modRel 4 0 4`。変数名は画面に合わせてください。"
  change TextII.modRel 4 0 4
  Hint "証人 -1 を選びます。"
  Hint (hidden := true) "入力例：`refine ⟨-1, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨-1, ?_⟩
  Hint "具体的な整数の計算を行います。"
  Hint (hidden := true) "入力例：`norm_num`。変数名は画面に合わせてください。"
  norm_num

NewTheorem TextII.mod4To2Surjective

Conclusion "0 と 4 は法4の同じ商型の元です。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 同値性の証明に帰着します。 Lean：`apply Quotient.sound`\n2. 定義上等しい具体的な式に読み替える。 合同関係を明示します。 Lean：`change TextII.modRel 4 0 4`\n3. 現在のゴールに対応する証明操作を行う。 証人 -1 を選びます。 Lean：`refine ⟨-1, ?_⟩`\n4. 具体的な数値を計算する。 具体的な整数の計算を行います。 Lean：`norm_num`"
