import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 39
Title "1 の位置を部分集合にする"

Introduction "
一本の二値列を見て、1 のある位置だけメモしたら、どんな集合ができますか。

`TextII.bitsToSet s` を自然数の部分集合と見て、位置 n がメモに載る条件を読み取ります。
"

/-- 1 の位置を部分集合にする。 -/
Statement (s : TextII.BitSeq) (n : ℕ) : n ∈ TextII.bitsToSet s ↔ s n = true := by
  Hint "位置を集める集合の定義を開いたとき、所属条件と右辺を比べてください。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.bitsToSet

NewTheorem TextII.irrationalRealsNotCountable

Conclusion "
### 証明を振り返る
`n ∈ TextII.bitsToSet s` は `s n = true` を表します。例えばすべて 0 の列は空集合に、すべて 1 の列は自然数全体に対応します。
"
