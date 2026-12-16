import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 33
Title "演習28.10(1)：商型上の整数の加法"

Introduction "第26ワールドの MyInt と intAdd を再利用します。結果は整数0です。"

/-- 演習28.10(1)：商型上の整数の加法。 -/
Statement : TextII.intAdd (TextII.mkInt (1, 4)) (TextII.mkInt (5, 2)) = TextII.mkInt (0, 0) := by
  Hint "代表元上の加法を計算します。"
  Hint (hidden := true) "入力例：`change TextII.mkInt (6, 6) = TextII.mkInt (0, 0)`。変数名は画面に合わせてください。"
  change TextII.mkInt (6, 6) = TextII.mkInt (0, 0)
  Hint "同値類の等号を代表元の関係に帰着します。"
  Hint (hidden := true) "入力例：`apply Quotient.sound`。変数名は画面に合わせてください。"
  apply Quotient.sound
  Hint "整数の同値関係を自然数の等号に展開します。"
  Hint (hidden := true) "入力例：`change 6 + 0 = 6 + 0`。変数名は画面に合わせてください。"
  change 6 + 0 = 6 + 0
  Hint "数値を確認します。"
  Hint (hidden := true) "入力例：`norm_num`。変数名は画面に合わせてください。"
  norm_num

NewTheorem TextII.russellImpossible

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 代表元上の加法を計算します。 Lean：`change TextII.mkInt (6, 6) = TextII.mkInt (0, 0)`\n2. 結論を導く定理の前提を新たな目標とする。 同値類の等号を代表元の関係に帰着します。 Lean：`apply Quotient.sound`\n3. 定義上等しい具体的な式に読み替える。 整数の同値関係を自然数の等号に展開します。 Lean：`change 6 + 0 = 6 + 0`\n4. 具体的な数値を計算する。 数値を確認します。 Lean：`norm_num`"
