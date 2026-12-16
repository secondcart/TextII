import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 32
Title "商型上の有理数：1/2+1/2"

Introduction "商型上の有理数：1/2+1/2。定義と既習の定理を一つずつ使いましょう。"

/-- 商型上の有理数：1/2+1/2。 -/
Statement : TextII.ratAdd (TextII.mkRat (TextII.frac 1 2 (by norm_num))) (TextII.mkRat (TextII.frac 1 2 (by norm_num))) = TextII.mkRat (TextII.frac 1 1 (by norm_num)) := by
  Hint "代表元の計算を同値関係に帰着します。"
  Hint (hidden := true) "入力例：`apply Quotient.sound`。変数名は画面に合わせてください。"
  apply Quotient.sound
  Hint "交差積を明示します。"
  Hint (hidden := true) "入力例：`change (4 : ℤ) * 1 = 4 * 1`。変数名は画面に合わせてください。"
  change (4 : ℤ) * 1 = 4 * 1
  Hint "計算します。"
  Hint (hidden := true) "入力例：`norm_num`。変数名は画面に合わせてください。"
  norm_num

NewDefinition TextII.ratAdd
NewTheorem TextII.ratMulRespect

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 代表元の計算を同値関係に帰着します。 Lean：`apply Quotient.sound`\n2. 定義上等しい具体的な式に読み替える。 交差積を明示します。 Lean：`change (4 : ℤ) * 1 = 4 * 1`\n3. 具体的な数値を計算する。 計算します。 Lean：`norm_num`"
