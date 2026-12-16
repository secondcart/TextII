import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 27
Title "値の一致は尾部でも維持される"

Introduction "値の一致は尾部でも維持される。\n\nこの問題の最初の方針：後で利用する中間結果を証明する。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- 値の一致は尾部でも維持される。 -/
Statement (a b : TextII.BitSeq) (h : TextII.ternary a = TextII.ternary b) : TextII.ternary (TextII.tailSeq a) = TextII.ternary (TextII.tailSeq b) := by
  Hint (strict := true) "先頭が一致することを取り出します。"
  Hint (hidden := true) "入力例：`have hh := TextII.headEq a b h`。変数名は画面に合わせてください。"
  have hh := TextII.headEq a b h
  Hint "級数を分解し、先頭の等号で書き換えます。"
  Hint (hidden := true) "入力例：`rw [TextII.headTail a, TextII.headTail b, hh] at h`。変数名は画面に合わせてください。"
  rw [TextII.headTail a, TextII.headTail b, hh] at h
  Hint "共通の先頭項を消去して尾部の等号を得ます。"
  Hint (hidden := true) "入力例：`linarith`。変数名は画面に合わせてください。"
  linarith

NewTheorem TextII.headEq

Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 後で利用する中間結果を証明する。 先頭が一致することを取り出します。 Lean：`have hh := TextII.headEq a b h`\n2. 等式または同値を用いて書き換える。 級数を分解し、先頭の等号で書き換えます。 Lean：`rw [TextII.headTail a, TextII.headTail b, hh] at h`\n3. 線形の等式・不等式から結論を導く。 共通の先頭項を消去して尾部の等号を得ます。 Lean：`linarith`"
