import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 34
Title "演習28.10(2)：商型上の整数の乗法"

Introduction "代表元は異なっても同値類は一致します。結果は整数−3です。"

/-- 演習28.10(2)：商型上の整数の乗法。 -/
Statement : TextII.intMul (TextII.mkInt (2, 3)) (TextII.mkInt (4, 1)) = TextII.mkInt (0, 3) := by
  Hint "代表元上の乗法を計算します。"
  change TextII.mkInt (11, 14) = TextII.mkInt (0, 3)
  Hint "同値類の等号を代表元の関係に帰着します。"
  apply Quotient.sound
  Hint "同値関係の定義を展開します。"
  change 11 + 3 = 14 + 0
  Hint "自然数の計算を確認します。"
  norm_num

NewTheorem TextII.intAddExercise

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。"
