import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 23
Title "先頭が0なら値は1/3以下"

Introduction "先頭が0なら値は1/3以下。\n\nこの問題の最初の方針：後で利用する中間結果を証明する。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- 先頭が0なら値は1/3以下。 -/
Statement (s : TextII.BitSeq) (h : s 0 = false) : TextII.ternary s ≤ 1 / 3 := by
  Hint (strict := true) "尾部の値が1以下であることを取り出します。"
  Hint (hidden := true) "入力例：`have hb := (TextII.ternaryBounds (TextII.tailSeq s)).2`。変数名は画面に合わせてください。"
  have hb := (TextII.ternaryBounds (TextII.tailSeq s)).2
  Hint "先頭と尾部に分解し、先頭を false に書き換えます。"
  Hint (hidden := true) "入力例：`rw [TextII.headTail s, h]`。変数名は画面に合わせてください。"
  rw [TextII.headTail s, h]
  Hint "false の桁は実数0です。"
  Hint (hidden := true) "入力例：`change (2 / 3 : ℝ) * 0 + (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s) ≤ 1 / 3`。変数名は画面に合わせてください。"
  change (2 / 3 : ℝ) * 0 + (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s) ≤ 1 / 3
  Hint "尾部の上界から線形不等式を示します。"
  Hint (hidden := true) "入力例：`linarith`。変数名は画面に合わせてください。"
  linarith

NewTheorem TextII.ternaryBounds TextII.headTail

Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 尾部の値が1以下であることを取り出します。 Lean：`have hb := (TextII.ternaryBounds (TextII.tailSeq s)).2`\n2. 等式または同値を用いて書き換える。 先頭と尾部に分解し、先頭を false に書き換えます。 Lean：`rw [TextII.headTail s, h]`\n3. 定義上等しい具体的な式に読み替える。 false の桁は実数0です。 Lean：`change (2 / 3 : ℝ) * 0 + (1 / 3 : ℝ) * TextII.ternary (TextII.tailSeq s) ≤ 1 / 3`\n4. 線形の等式・不等式から結論を導く。 尾部の上界から線形不等式を示します。 Lean：`linarith`"
