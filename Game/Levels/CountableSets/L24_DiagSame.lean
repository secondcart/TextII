import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 24
Title "等しい番号なら同じ対角線"

Introduction "等しい番号なら同じ対角線。各段階で仮定とゴールの対応を確認しましょう。"

/-- 等しい番号なら同じ対角線。 -/
Statement (a b c d : ℕ) (h : TextII.diagCode (a, b) = TextII.diagCode (c, d)) : a + b = c + d := by
  Hint "対角線の和が異なると仮定します。"
  Hint (hidden := true) "入力例：`by_contra hn`。変数名は画面に合わせてください。"
  by_contra hn
  Hint (strict := true) "最初の対角線が小さいかで分けます。"
  Hint (hidden := true) "入力例：`by_cases hl : a + b < c + d`。変数名は画面に合わせてください。"
  by_cases hl : a + b < c + d
  Hint (strict := true) "番号が真に小さくなります。"
  Hint (hidden := true) "入力例：`have ht := TextII.diagSeparated a b c d hl`。変数名は画面に合わせてください。"
  have ht := TextII.diagSeparated a b c d hl
  Hint "番号の等号と矛盾します。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega
  Hint (strict := true) "等しくも小さくもなければ逆向きに小さいです。"
  Hint (hidden := true) "入力例：`have hg : c + d < a + b := by omega`。変数名は画面に合わせてください。"
  have hg : c + d < a + b := by omega
  Hint (strict := true) "逆向きの番号の狭義不等式を得ます。"
  Hint (hidden := true) "入力例：`have ht := TextII.diagSeparated c d a b hg`。変数名は画面に合わせてください。"
  have ht := TextII.diagSeparated c d a b hg
  Hint "番号の等号と矛盾します。"
  Hint (hidden := true) "入力例：`omega`。変数名は画面に合わせてください。"
  omega

NewTheorem TextII.diagSeparated

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 結論の否定を仮定して矛盾を導く。 対角線の和が異なると仮定します。 Lean：`by_contra hn`\n2. 命題の真偽で場合分けする。 最初の対角線が小さいかで分けます。 Lean：`by_cases hl : a + b < c + d`\n3. 後で利用する中間結果を証明する。 番号が真に小さくなります。 Lean：`have ht := TextII.diagSeparated a b c d hl`\n4. 整数・自然数の線形算術を確認する。 番号の等号と矛盾します。 Lean：`omega`\n5. 後で利用する中間結果を証明する。 等しくも小さくもなければ逆向きに小さいです。 Lean：`have hg : c + d < a + b := by omega`\n6. 後で利用する中間結果を証明する。 逆向きの番号の狭義不等式を得ます。 Lean：`have ht := TextII.diagSeparated c d a b hg`\n7. 整数・自然数の線形算術を確認する。 番号の等号と矛盾します。 Lean：`omega`"
