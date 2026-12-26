import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 24
Title "先頭が true なら三進級数の値は 2/3 以上"

Introduction "
第23問とは逆に、先頭が `true` なら、残りがどんな列でもどこまでの値が保証されますか。

三進展開での最初の桁は 2 です。`TextII.codingOnePrefix` でその寄与を取り出せます。
"

/-- 先頭が true なら三進級数の値は 2/3 以上。 -/
Statement (s : TextII.BitSeq) (h : s 0 = true) : 2 / 3 ≤ TextII.ternary s := by
  Hint "先頭が `true` のときの公式で、2/3 が加わる形にしましょう。"
  Hint (hidden := true) "入力例　`rw [TextII.codingOnePrefix {s} {h}]`"
  rw [TextII.codingOnePrefix s h]
  Hint "残りの寄与が非負なら十分です。下から評価する補題を使います。"
  Hint (hidden := true) "入力例　`apply TextII.codingUpperThird`"
  apply TextII.codingUpperThird
  Hint "尾部に対する第18問の連言から、下界の方を取り出します。"
  Hint (hidden := true) "入力例　`exact (TextII.ternaryBounds (TextII.tailSeq {s})).1`"
  exact (TextII.ternaryBounds (TextII.tailSeq s)).1

NewTheorem TextII.codingUpperThird TextII.codingOnePrefix

Conclusion "
### 証明を振り返る
先頭だけで 2/3 を得ます。第18問より尾部の値は非負なので、その 1/3 倍を足しても 2/3 を下回りません。残りがすべて `false` なら下端に届きます。
"
