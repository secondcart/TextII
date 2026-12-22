import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 24
Title "等しい番号なら同じ対角線"

Introduction "
番号が一致した二つの組が、違う対角線にあると仮定してみましょう。どちらが先に来ても第23問と両立するでしょうか。
"

/-- 等しい番号なら同じ対角線。 -/
Statement (a b c d : ℕ) (h : TextII.diagCode (a, b) = TextII.diagCode (c, d)) : a + b = c + d := by
  Hint "対角線の和が異なると仮定します。"
  Hint (hidden := true) "入力例　`by_contra hn`"
  by_contra hn
  Hint (strict := true) "最初の対角線が小さいかで分けます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hl : {a} + {b} < {c} + {d}`"
  by_cases hl : a + b < c + d
  Hint (strict := true) "番号が真に小さくなります。"
  Hint (hidden := true) (strict := true) "入力例　`have ht := TextII.diagSeparated {a} {b} {c} {d} {hl}`"
  have ht := TextII.diagSeparated a b c d hl
  Hint "番号の等号と矛盾します。"
  Hint (hidden := true) "入力例　`omega`"
  omega
  Hint (strict := true) "等しくも小さくもなければ逆向きに小さいです。"
  Hint (hidden := true) (strict := true) "入力例　`have hg : {c} + {d} < {a} + {b} := by omega`"
  have hg : c + d < a + b := by omega
  Hint (strict := true) "逆向きの番号の狭義不等式を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have ht := TextII.diagSeparated {c} {d} {a} {b} {hg}`"
  have ht := TextII.diagSeparated c d a b hg
  Hint "番号の等号と矛盾します。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.diagSeparated

Conclusion "
### 証明を振り返る
和が異なれば、どちらか一方が小さくなります。どちらの順でも第23問により番号に大小が生じ、仮定に矛盾します。`by_contra` の背理法と `by_cases` の場合分けで排中律を使いました。自然数の等号と大小は判定可能なので、ここでの排中律はそれぞれの判定からも得られます。
"
