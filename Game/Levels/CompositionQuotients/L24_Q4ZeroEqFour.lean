import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 24
Title "反例の準備：法4で0と4は同値"

Introduction "法4では 0 - 4 = 4 × (-1) です。"

/-- 反例の準備：法4で0と4は同値。 -/
Statement : TextII.qmod 4 0 = TextII.qmod 4 4 := by
  Hint "同値性の証明に帰着します。"
  apply Quotient.sound
  Hint "合同関係を明示します。"
  change TextII.modRel 4 0 4
  Hint "証人 -1 を選びます。"
  refine ⟨-1, ?_⟩
  Hint "具体的な整数の計算を行います。"
  norm_num

NewTheorem TextII.mod4To2Surjective

Conclusion "0 と 4 は法4の同じ商型の元です。"
