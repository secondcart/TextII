import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 21
Title "三角数の単調性"

Introduction "三角数の単調性。各段階で仮定とゴールの対応を確認しましょう。"

/-- 三角数の単調性。 -/
Statement : Monotone TextII.tri := by
  Hint "隣り合う自然数の比較に帰着します。"
  Hint (hidden := true) "入力例：`apply monotone_nat_of_le_succ`。変数名は画面に合わせてください。"
  apply monotone_nat_of_le_succ
  Hint "任意の段階を取ります。"
  Hint (hidden := true) "入力例：`intro n`。変数名は画面に合わせてください。"
  intro n
  Hint "再帰定義を一段展開します。"
  Hint (hidden := true) "入力例：`change TextII.tri n ≤ TextII.tri n + (n + 1)`。変数名は画面に合わせてください。"
  change TextII.tri n ≤ TextII.tri n + (n + 1)
  Hint "自然数の加法によって値は減りません。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewDefinition Monotone
NewTheorem monotone_nat_of_le_succ TextII.triTwice

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 隣り合う自然数の比較に帰着します。 Lean：`apply monotone_nat_of_le_succ`\n2. 仮定を置くか、任意の対象を固定する。 任意の段階を取ります。 Lean：`intro n`\n3. 定義上等しい具体的な式に読み替える。 再帰定義を一段展開します。 Lean：`change TextII.tri n ≤ TextII.tri n + (n + 1)`\n4. 整数・自然数の線形算術を確認する。 自然数の加法によって値は減りません。 Lean：`omega`"
