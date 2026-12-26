import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 27
Title "Bool の表から対角集合を求める"

Introduction "
`TextII.cantorTwoMap` の二行で、行番号と同じ元を探しましょう。どの行番号が対角集合に入るでしょうか。

| 行番号 | 行に書かれた集合 |
| --- | --- |
| `false` | `{false, true}` |
| `true` | `{false}` |
"

/-- Bool の表から対角集合を求める。 -/
Statement : TextII.cantorDiagonal TextII.cantorTwoMap = ({true} : Set Bool) := by
  Hint "一点集合との等号を、各行番号が両辺に入る条件の同値に直します。"
  Hint (hidden := true) "入力例　`ext x`"
  ext x
  Hint "{x} の二つの場合に分け、定義を使ってそれぞれの行で所属を調べましょう。"
  Hint (hidden := true) "入力例　`cases {x} <;> simp [TextII.cantorDiagonal, TextII.cantorTwoMap]`"
  cases x <;> simp [TextII.cantorDiagonal, TextII.cantorTwoMap]

NewDefinition TextII.cantorTwoMap
NewTheorem TextII.cantorBoolNoEquivByCard

Conclusion "
### 紙の証明
`false` は自分の行に入っているので、対角集合から外れます。`true` の行には `false` しかないので、`true` は対角集合に入ります。したがって対角集合は `{true}` です。
"
