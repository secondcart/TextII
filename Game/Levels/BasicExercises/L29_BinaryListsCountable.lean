import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 29
Title "演習28.7-C：具体的な符号化による可算性"

Introduction "可算性には自然数への単射で十分です。この符号化の全射性までは証明しません。"

/-- 演習28.7-C：具体的な符号化による可算性。 -/
Statement : Countable (List Bool) := by
  Hint "自然数への単射から定義域の可算性を得ます。"
  exact TextII.binaryCodeInj.countable

NewTheorem TextII.binaryCodeInj

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。"
