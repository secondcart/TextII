import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 36
Title "演習28.11-B：符号反転は全単射"

Introduction "一つ前の問題の逆写像の性質で構成した Equiv を利用します。"

/-- 演習28.11-B：符号反転は全単射。 -/
Statement : Function.Bijective TextII.negEquiv := by
  Hint "単射性と全射性を取り出します。"
  constructor
  Hint "単射性です。"
  exact TextII.negEquiv.injective
  Hint "全射性です。"
  exact TextII.negEquiv.surjective

NewDefinition TextII.negEquiv
NewTheorem TextII.negInv

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。"
