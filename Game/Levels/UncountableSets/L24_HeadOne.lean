import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 24
Title "先頭が1なら値は2/3以上"

Introduction "
三進符号で先頭の桁が 0 なら値は左の三分の一、2 なら右の三分の一に入ります。二つの区間のすき間を使って先頭を読み取ります。

区間の端の評価を適用します。尾部の下側の評価が残ります。
"

/-- 先頭が1なら値は2/3以上。 -/
Statement (s : TextII.BitSeq) (h : s 0 = true) : 2 / 3 ≤ TextII.ternary s := by
  Hint (strict := true) "先頭の値に対応する分解式で書き換えましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.codingOnePrefix {s} {h}]`"
  rw [TextII.codingOnePrefix s h]
  Hint (strict := true) "区間の端の評価を適用します。尾部の下側の評価が残ります。"
  Hint (hidden := true) (strict := true) "入力例　`apply TextII.codingUpperThird`"
  apply TextII.codingUpperThird
  Hint (strict := true) "尾部も 0–1 列です。与えられた評価から必要な側を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`exact (TextII.ternaryBounds (TextII.tailSeq {s})).1`"
  exact (TextII.ternaryBounds (TextII.tailSeq s)).1

NewTheorem TextII.codingUpperThird TextII.codingOnePrefix

Conclusion "
### 証明を振り返る
先頭が 1 のとき、三進符号の最初の項だけで 2/3 になります。残りはすべて非負なので、全体が 2/3 を下回ることはありません。
"
