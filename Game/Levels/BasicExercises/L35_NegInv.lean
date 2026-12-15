import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 35
Title "演習28.11-A：符号の反転は自身が逆写像"

Introduction "符号反転が全単射であることを示す準備です。"

/-- 演習28.11-A：符号の反転は自身が逆写像。 -/
Statement (n : ℤ) : -(-n) = n := by
  Hint "符号を二回反転すると元に戻ります。"
  ring

NewTheorem TextII.intMulExercise

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。"
