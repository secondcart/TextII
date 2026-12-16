import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 17
Title "三元集合の例：対角集合を計算"

Introduction "
f(1) は 1 と 2 の集合、f(2) は空集合、f(3) は 1 と 3 の集合です。対角成分を反転すると 2 だけが残ります。
"

/-- 三元集合の例：対角集合を計算。 -/
Statement : TextII.cantorDiagonal TextII.cantorThreeMap = ({TextII.CantorThree.two} : Set TextII.CantorThree) := by
  Hint (strict := true) "集合の等号を所属の同値に変換します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.ext`"
  apply Set.ext
  Hint (strict := true) "任意の元 x を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x`"
  intro x
  Hint (strict := true) "三つの場合を調べ、それぞれ対角集合と写像の定義を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`cases {x} <;> simp [TextII.cantorDiagonal, TextII.cantorThreeMap]`"
  cases x <;> simp [TextII.cantorDiagonal, TextII.cantorThreeMap]

NewDefinition TextII.CantorThree TextII.cantorThreeMap
NewTheorem TextII.cantorThreeDiagonal

Conclusion "
### 証明を振り返る
三つの入力について、自分が自分の行き先に含まれるかを調べます。含まれなかったのは two だけなので、対角集合はその一点集合です。
"
