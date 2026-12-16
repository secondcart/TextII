import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 24
Title "等しい番号なら同じ対角線"

Introduction "
組 (a,b) を a+b が同じ対角線にまとめます。その行の先頭番号は T(a+b)、行内の位置は a です。

途中で `TextII.diagCode (a, b) < TextII.diagCode (c, d)` が分かると、どの条件に使えるでしょうか。
"

/-- 等しい番号なら同じ対角線。 -/
Statement (a b c d : ℕ) (h : TextII.diagCode (a, b) = TextII.diagCode (c, d)) : a + b = c + d := by
  Hint (strict := true) "対角線の和が異なると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`by_contra hn`"
  by_contra hn
  Hint (strict := true) "最初の対角線が小さいかで分けます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hl : {a} + {b} < {c} + {d}`"
  by_cases hl : a + b < c + d
  Hint (strict := true) "番号が真に小さくなります。途中で使う `TextII.diagCode ({a}, {b}) < TextII.diagCode ({c}, {d})` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have ht := TextII.diagSeparated {a} {b} {c} {d} {hl}`"
  have ht := TextII.diagSeparated a b c d hl
  Hint (strict := true) "番号の等号と矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega
  Hint (strict := true) "等しくも小さくもなければ逆向きに小さいです。"
  Hint (hidden := true) (strict := true) "入力例　`have hg : {c} + {d} < {a} + {b} := by omega`"
  have hg : c + d < a + b := by omega
  Hint (strict := true) "逆向きの番号の狭義不等式を得ます。途中で使う `TextII.diagCode ({c}, {d}) < TextII.diagCode ({a}, {b})` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have ht := TextII.diagSeparated {c} {d} {a} {b} {hg}`"
  have ht := TextII.diagSeparated c d a b hg
  Hint (strict := true) "番号の等号と矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.diagSeparated

Conclusion "
### 証明を振り返る
異なる対角線では番号の範囲が離れています。したがって番号が一致する二組では、まず成分の和が一致しなければなりません。
"
