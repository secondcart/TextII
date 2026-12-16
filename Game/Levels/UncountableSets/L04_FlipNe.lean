import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 4
Title "反転した値は元と異なる"

Introduction "
`BitSeq` は自然数から Bool への関数です。0 番目から順に false と true をそれぞれ 0 と 1 のように読んでください。

ここで示すのは `(!b) ≠ b` です。
"

/-- 反転した値は元と異なる。 -/
Statement (b : Bool) : (!b) ≠ b := by
  Hint (strict := true) "目標は `(!{b}) ≠ {b}` です。目標の最も外側にある記号に対応した操作を考えます。"
  Hint (hidden := true) (strict := true) "入力例　`cases {b} <;> decide`"
  cases b <;> decide

Conclusion "
### 証明を振り返る
false を反転すると true、true を反転すると false です。どちらの値でも必ず違いが生じることが対角線論法の鍵です。
"
