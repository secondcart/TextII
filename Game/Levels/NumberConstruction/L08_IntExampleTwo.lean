import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 8
Title "演習26.3(1)-B：整数−3の二つの表現"

Introduction "演習26.3(1)-B：整数−3の二つの表現。定義と既習の定理を一つずつ使いましょう。"

/-- 演習26.3(1)-B：整数−3の二つの表現。 -/
Statement : TextII.mkInt (0, 3) = TextII.mkInt (2, 5) := by
  Hint "代表元の関係を示します。"
  Hint (hidden := true) "入力例：`apply TextII.intMkEqOfRel`。変数名は画面に合わせてください。"
  apply TextII.intMkEqOfRel
  Hint "交差和を書きます。"
  Hint (hidden := true) "入力例：`change 0 + 5 = 3 + 2`。変数名は画面に合わせてください。"
  change 0 + 5 = 3 + 2
  Hint "両辺を計算します。"
  Hint (hidden := true) "入力例：`norm_num`。変数名は画面に合わせてください。"
  norm_num

NewTheorem TextII.intExampleOne

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 代表元の関係を示します。 Lean：`apply TextII.intMkEqOfRel`\n2. 定義上等しい具体的な式に読み替える。 交差和を書きます。 Lean：`change 0 + 5 = 3 + 2`\n3. 具体的な数値を計算する。 両辺を計算します。 Lean：`norm_num`"
