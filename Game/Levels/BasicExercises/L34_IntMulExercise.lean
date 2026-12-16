import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 34
Title "演習28.10(2)：商型上の整数の乗法"

Introduction "代表元は異なっても同値類は一致します。結果は整数−3です。"

/-- 演習28.10(2)：商型上の整数の乗法。 -/
Statement : TextII.intMul (TextII.mkInt (2, 3)) (TextII.mkInt (4, 1)) = TextII.mkInt (0, 3) := by
  Hint "代表元上の乗法を計算します。"
  Hint (hidden := true) "入力例：`change TextII.mkInt (11, 14) = TextII.mkInt (0, 3)`。変数名は画面に合わせてください。"
  change TextII.mkInt (11, 14) = TextII.mkInt (0, 3)
  Hint "同値類の等号を代表元の関係に帰着します。"
  Hint (hidden := true) "入力例：`apply Quotient.sound`。変数名は画面に合わせてください。"
  apply Quotient.sound
  Hint "同値関係の定義を展開します。"
  Hint (hidden := true) "入力例：`change 11 + 3 = 14 + 0`。変数名は画面に合わせてください。"
  change 11 + 3 = 14 + 0
  Hint "自然数の計算を確認します。"
  Hint (hidden := true) "入力例：`norm_num`。変数名は画面に合わせてください。"
  norm_num

NewTheorem TextII.intAddExercise

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 定義上等しい具体的な式に読み替える。 代表元上の乗法を計算します。 Lean：`change TextII.mkInt (11, 14) = TextII.mkInt (0, 3)`\n2. 結論を導く定理の前提を新たな目標とする。 同値類の等号を代表元の関係に帰着します。 Lean：`apply Quotient.sound`\n3. 定義上等しい具体的な式に読み替える。 同値関係の定義を展開します。 Lean：`change 11 + 3 = 14 + 0`\n4. 具体的な数値を計算する。 自然数の計算を確認します。 Lean：`norm_num`"
