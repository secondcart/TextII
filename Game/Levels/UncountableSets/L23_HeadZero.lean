import Game.Doc.Support
import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 23
Title "先頭が false なら三進級数の値は 1/3 以下"

Introduction "
最初の三進の桁が 0 のとき、残りの桁をどれだけ大きくしても越えられない境界はどこでしょうか。

`TextII.codingZeroPrefix` は第22問の分解式を `s 0 = false` の場合に使いやすくした補題です。
"

/-- 先頭が false なら三進級数の値は 1/3 以下。 -/
Statement (s : TextII.BitSeq) (h : s 0 = false) : TextII.ternary s ≤ 1 / 3 := by
  Hint "先頭が `false` のときの公式で、尾部だけが残る形にしましょう。"
  Hint (hidden := true) "入力例　`rw [TextII.codingZeroPrefix {s} {h}]`"
  rw [TextII.codingZeroPrefix s h]
  Hint "1/3 を掛けた値を上から評価する補題を使います。"
  Hint (hidden := true) "入力例　`apply TextII.codingLowerThird`"
  apply TextII.codingLowerThird
  Hint "第18問を尾部に使い、連言から上界を取り出してください。"
  Hint (hidden := true) "入力例　`exact (TextII.ternaryBounds (TextII.tailSeq {s})).2`"
  exact (TextII.ternaryBounds (TextII.tailSeq s)).2

NewTheorem TextII.ternaryBounds TextII.headTail TextII.codingLowerThird TextII.codingZeroPrefix not_lt_of_ge Summable.tsum_eq_zero_add

Conclusion "
### 証明を振り返る
先頭の寄与は 0 です。第18問より尾部の値は高々 1 なので、その 1/3 倍は高々 1/3 です。残りがすべて `true` なら上端に届きます。
"
