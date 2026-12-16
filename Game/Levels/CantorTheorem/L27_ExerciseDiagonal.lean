import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 27
Title "対角集合を求める"

Introduction "
false は自分の像に属し、true は自分の像に属しません。反転した対角集合は true だけを含みます。
"

/-- 対角集合を求める。 -/
Statement : TextII.cantorDiagonal TextII.cantorTwoMap = ({true} : Set Bool) := by
  Hint (strict := true) "集合の外延性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.ext`"
  apply Set.ext
  Hint (strict := true) "二元集合の任意の元 x を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x`"
  intro x
  Hint (strict := true) "false と true の両方で所属条件を確認します。"
  Hint (hidden := true) (strict := true) "入力例　`cases {x} <;> simp [TextII.cantorDiagonal, TextII.cantorTwoMap]`"
  cases x <;> simp [TextII.cantorDiagonal, TextII.cantorTwoMap]

NewDefinition TextII.cantorTwoMap
NewTheorem TextII.cantorExerciseDiagonal

Conclusion "
### 紙の証明
false の像は二元すべてを含むので false 自身も入る。true の像は false しか含まないので true 自身は入らない。よって自分の像に入らない元は true だけである。
"
