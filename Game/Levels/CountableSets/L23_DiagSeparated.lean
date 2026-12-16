import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 23
Title "異なる対角線の番号は重ならない"

Introduction "異なる対角線の番号は重ならない。各段階で仮定とゴールの対応を確認しましょう。"

/-- 異なる対角線の番号は重ならない。 -/
Statement (a b c d : ℕ) (h : a + b < c + d) : TextII.diagCode (a, b) < TextII.diagCode (c, d) := by
  Hint (strict := true) "次の対角線の開始番号を単調性で比較します。"
  Hint (hidden := true) "入力例：`have ht : TextII.tri (a + b + 1) ≤ TextII.tri (c + d) := TextII.triMono (by omega)`。変数名は画面に合わせてください。"
  have ht : TextII.tri (a + b + 1) ≤ TextII.tri (c + d) := TextII.triMono (by omega)
  Hint "三角数の再帰定義を展開します。"
  Hint (hidden := true) "入力例：`change TextII.tri (a + b) + (a + b + 1) ≤ TextII.tri (c + d) at ht`。変数名は画面に合わせてください。"
  change TextII.tri (a + b) + (a + b + 1) ≤ TextII.tri (c + d) at ht
  Hint "番号付けの定義を展開します。"
  Hint (hidden := true) "入力例：`change TextII.tri (a + b) + a < TextII.tri (c + d) + c`。変数名は画面に合わせてください。"
  change TextII.tri (a + b) + a < TextII.tri (c + d) + c
  Hint "前の対角線の最後は次の対角線の開始より小さいです。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega


Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 次の対角線の開始番号を単調性で比較します。 Lean：`have ht : TextII.tri (a + b + 1) ≤ TextII.tri (c + d) := TextII.triMono (by omega)`\n2. 定義上等しい具体的な式に読み替える。 三角数の再帰定義を展開します。 Lean：`change TextII.tri (a + b) + (a + b + 1) ≤ TextII.tri (c + d) at ht`\n3. 定義上等しい具体的な式に読み替える。 番号付けの定義を展開します。 Lean：`change TextII.tri (a + b) + a < TextII.tri (c + d) + c`\n4. 整数・自然数の線形算術を確認する。 前の対角線の最後は次の対角線の開始より小さいです。 Lean：`omega`"
