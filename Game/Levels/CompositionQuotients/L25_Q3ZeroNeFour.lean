import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 25
Title "反例の準備：法3で0と4は異なる"

Introduction "法3では 0 - 4 が3の倍数ではありません。"

/-- 反例の準備：法3で0と4は異なる。 -/
Statement : TextII.qmod 3 0 ≠ TextII.qmod 3 4 := by
  Hint "商型の等号を仮定します。"
  intro heq
  Hint "Quotient.exact で合同関係を取り出します。"
  have hr : TextII.modRel 3 0 4 := Quotient.exact heq
  Hint "整数の証人を取り出します。"
  rcases hr with ⟨k, hk⟩
  Hint "整数の一次等式が不可能であることを omega で示します。"
  omega

NewTheorem TextII.q4ZeroEqFour

Conclusion "法4と法3では代表元の同一視が異なります。"
