import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 24
Title "空でない列の符号は正"

Introduction "空列だけが符号0になる理由を確認します。"

/-- 空でない列の符号は正。 -/
Statement (b : Bool) (l : List Bool) : 0 < TextII.binaryCode (b :: l) := by
  Hint "先頭のビットで場合分けします。"
  Hint (hidden := true) "入力例：`cases b`。変数名は画面に合わせてください。"
  cases b
  Hint "falseの再帰規則を展開します。"
  Hint (hidden := true) "入力例：`change 0 < 2 * TextII.binaryCode l + 1`。変数名は画面に合わせてください。"
  change 0 < 2 * TextII.binaryCode l + 1
  Hint "自然数の符号に1を足すので正です。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega
  Hint "trueの再帰規則を展開します。"
  Hint (hidden := true) "入力例：`change 0 < 2 * TextII.binaryCode l + 2`。変数名は画面に合わせてください。"
  change 0 < 2 * TextII.binaryCode l + 2
  Hint "自然数の符号に2を足すので正です。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem TextII.binaryCodeExample

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 先頭のビットで場合分けします。 Lean：`cases b`\n2. 定義上等しい具体的な式に読み替える。 falseの再帰規則を展開します。 Lean：`change 0 < 2 * TextII.binaryCode l + 1`\n3. 整数・自然数の線形算術を確認する。 自然数の符号に1を足すので正です。 Lean：`omega`\n4. 定義上等しい具体的な式に読み替える。 trueの再帰規則を展開します。 Lean：`change 0 < 2 * TextII.binaryCode l + 2`\n5. 整数・自然数の線形算術を確認する。 自然数の符号に2を足すので正です。 Lean：`omega`"
