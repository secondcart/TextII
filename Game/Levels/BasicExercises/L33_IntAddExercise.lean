import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 33
Title "演習28.10(1)：商型上の整数の加法"

Introduction "第26ワールドの MyInt と intAdd を再利用します。結果は整数0です。"

/-- 演習28.10(1)：商型上の整数の加法。 -/
Statement : TextII.intAdd (TextII.mkInt (1, 4)) (TextII.mkInt (5, 2)) = TextII.mkInt (0, 0) := by
  Hint "代表元上の加法を計算します。"
  change TextII.mkInt (6, 6) = TextII.mkInt (0, 0)
  Hint "同値類の等号を代表元の関係に帰着します。"
  apply Quotient.sound
  Hint "整数の同値関係を自然数の等号に展開します。"
  change 6 + 0 = 6 + 0
  Hint "数値を確認します。"
  norm_num

NewTheorem TextII.russellImpossible

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。"
