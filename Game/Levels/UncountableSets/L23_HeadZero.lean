import Game.Doc.Support
import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 23
Title "先頭が0なら値は1/3以下"

Introduction "
三進符号で先頭の桁が 0 なら値は左の三分の一、2 なら右の三分の一に入ります。二つの区間のすき間を使って先頭を読み取ります。

区間の端の評価を適用します。尾部の上側の評価が残ります。
"

/-- 先頭が0なら値は1/3以下。 -/
Statement (s : TextII.BitSeq) (h : s 0 = false) : TextII.ternary s ≤ 1 / 3 := by
  Hint (strict := true) "先頭の値に対応する分解式で書き換えましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.codingZeroPrefix {s} {h}]`"
  rw [TextII.codingZeroPrefix s h]
  Hint (strict := true) "区間の端の評価を適用します。尾部の上側の評価が残ります。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.codingLowerThird`"
  apply TextII.codingLowerThird
  Hint (strict := true) "尾部も 0–1 列です。与えられた評価から必要な側を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`exact (TextII.ternaryBounds (TextII.tailSeq {s})).2`"
  exact (TextII.ternaryBounds (TextII.tailSeq s)).2

NewTheorem TextII.ternaryBounds TextII.headTail TextII.codingLowerThird TextII.codingZeroPrefix not_lt_of_ge

Conclusion "
### 証明を振り返る
先頭が 0 のとき、その桁の寄与は 0 です。残りの列の値は 1 以下なので、全体はその 1/3 倍の 1/3 以下です。
"
