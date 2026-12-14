import Game.Topics.CompositionQuotients

World "CompositionQuotients"
Level 8
Title "中間集合の反例：合成は全単射"

Introduction "第14回の oneToTwo と twoToOne を再利用します。Unit は一元型です。"

/-- 中間集合の反例：合成は全単射。 -/
Statement : Function.Bijective (TextII.twoToOne ∘ TextII.oneToTwo) := by
  Hint "単射性と全射性を分けます。"
  constructor
  Hint "単射性の仮定を導入します。"
  intro a b hab
  Hint "Unit の元 a の場合分けをします。"
  cases a
  Hint "Unit の元 b の場合分けをします。"
  cases b
  Hint "両者は同じ元です。"
  rfl
  Hint "任意の出力 c を取ります。"
  intro c
  Hint "Unit の唯一の元の場合に帰着します。"
  cases c
  Hint "証人 () とその等号を与えます。"
  exact ⟨(), rfl⟩

NewTheorem TextII.exercise16_2

Conclusion "中間集合 Bool の true は合成では使われません。"
