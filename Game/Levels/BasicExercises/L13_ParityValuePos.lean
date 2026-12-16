import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 13
Title "演習28.6-A：番号が正である"

Introduction "教科書の自然数は1から始まります。falseを0、trueを1とみなします。"

/-- 演習28.6-A：番号が正である。 -/
Statement (n : ℕ) (hn : 0 < n) (b : Bool) : 0 < TextII.parityValue n b := by
  Hint "ビットの二通りを考えます。"
  Hint (hidden := true) "入力例：`cases b`。変数名は画面に合わせてください。"
  cases b
  Hint "falseの場合の定義を展開します。"
  Hint (hidden := true) "入力例：`change 0 < 2 * n - 1`。変数名は画面に合わせてください。"
  change 0 < 2 * n - 1
  Hint "nの正値性から従います。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega
  Hint "trueの場合の定義を展開します。"
  Hint (hidden := true) "入力例：`change 0 < 2 * n`。変数名は画面に合わせてください。"
  change 0 < 2 * n
  Hint "nの正値性から従います。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewDefinition TextII.parityValue
NewTheorem TextII.reviewClassEqIff

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 ビットの二通りを考えます。 Lean：`cases b`\n2. 定義上等しい具体的な式に読み替える。 falseの場合の定義を展開します。 Lean：`change 0 < 2 * n - 1`\n3. 整数・自然数の線形算術を確認する。 nの正値性から従います。 Lean：`omega`\n4. 定義上等しい具体的な式に読み替える。 trueの場合の定義を展開します。 Lean：`change 0 < 2 * n`\n5. 整数・自然数の線形算術を確認する。 nの正値性から従います。 Lean：`omega`"
