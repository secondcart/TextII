import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 11
Title "加法の結果を整数5として表す"

Introduction "加法の結果を整数5として表す。定義と既習の定理を一つずつ使いましょう。"

/-- 加法の結果を整数5として表す。 -/
Statement : TextII.intAdd (TextII.mkInt (3, 1)) (TextII.mkInt (4, 1)) = TextII.mkInt (5, 0) := by
  Hint "代表元に対する計算結果を使います。"
  Hint (hidden := true) "入力例：`rw [TextII.intAddMk]`。変数名は画面に合わせてください。"
  rw [TextII.intAddMk]
  Hint "同値関係を証明します。"
  Hint (hidden := true) "入力例：`apply TextII.intMkEqOfRel`。変数名は画面に合わせてください。"
  apply TextII.intMkEqOfRel
  Hint "交差和を展開します。"
  Hint (hidden := true) "入力例：`change 7 + 0 = 2 + 5`。変数名は画面に合わせてください。"
  change 7 + 0 = 2 + 5
  Hint "計算して終了します。"
  Hint (hidden := true) "入力例：`norm_num`。変数名は画面に合わせてください。"
  norm_num

NewTheorem TextII.intAddMk

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 等式または同値を用いて書き換える。 代表元に対する計算結果を使います。 Lean：`rw [TextII.intAddMk]`\n2. 結論を導く定理の前提を新たな目標とする。 同値関係を証明します。 Lean：`apply TextII.intMkEqOfRel`\n3. 定義上等しい具体的な式に読み替える。 交差和を展開します。 Lean：`change 7 + 0 = 2 + 5`\n4. 具体的な数値を計算する。 計算して終了します。 Lean：`norm_num`"
