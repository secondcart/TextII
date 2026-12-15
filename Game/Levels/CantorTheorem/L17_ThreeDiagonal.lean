import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 17
Title "三元集合の例：対角集合を計算"

Introduction "教科書の f(1) は 1 と 2 の集合、f(2) は空集合、f(3) は 1 と 3 の集合です。対角成分を反転すると 2 だけが残ります。"

/-- 三元集合の例：対角集合を計算。 -/
Statement : TextII.cantorDiagonal TextII.cantorThreeMap = ({TextII.CantorThree.two} : Set TextII.CantorThree) := by
  Hint "集合の等号を所属の同値に変換します。"
  apply Set.ext
  Hint "任意の元 x を取ります。"
  intro x
  Hint "三つの場合を調べ、それぞれ対角集合と写像の定義を展開します。"
  cases x <;> simp [TextII.cantorDiagonal, TextII.cantorThreeMap]

NewDefinition TextII.CantorThree TextII.cantorThreeMap
NewTheorem TextII.cantorThreeDiagonal

Conclusion "三元集合の例：対角集合を計算を確認しました。"
