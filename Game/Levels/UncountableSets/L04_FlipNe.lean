import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 4
Title "反転した値は元と異なる"

Introduction "
どんな値を渡されても、必ずそれとは違う値を返すにはどうすればよいでしょうか。

`!b` は真偽値 b の反転です。命題の否定 `¬ P` と違い、結果も `Bool` の値になります。
"

/-- 反転した値は元と異なる。 -/
Statement (b : Bool) : (!b) ≠ b := by
  Hint "{b} が取り得る二つの値に分ければ、それぞれ計算で不一致を調べられます。"
  Hint (hidden := true) "入力例　`cases {b} <;> decide`"
  cases b <;> decide

Conclusion "
### 証明を振り返る
`false` を反転すると `true`、`true` を反転すると `false` です。どちらでも元と異なるので、反転で変わらない値はありません。
"
