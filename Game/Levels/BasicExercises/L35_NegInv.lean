import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 35
Title "演習28.11-A：符号の反転は自身が逆写像"

Introduction "符号反転が全単射であることを示す準備です。"

/-- 演習28.11-A：符号の反転は自身が逆写像。 -/
Statement (n : ℤ) : -(-n) = n := by
  Hint "符号を二回反転すると元に戻ります。"
  Hint (hidden := true) "入力例：`ring`。変数名は画面に合わせてください。"
  ring

NewTheorem TextII.intMulExercise

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 環の演算規則で多項式の等式を確認する。 符号を二回反転すると元に戻ります。 Lean：`ring`"
