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
  Hint (hidden := true) "入力例：`apply Set.ext`。変数名は画面に合わせてください。"
  apply Set.ext
  Hint "任意の元 x を取ります。"
  Hint (hidden := true) "入力例：`intro x`。変数名は画面に合わせてください。"
  intro x
  Hint "三つの場合を調べ、それぞれ対角集合と写像の定義を展開します。"
  Hint (hidden := true) "入力例：`cases x <;> simp [TextII.cantorDiagonal, TextII.cantorThreeMap]`。変数名は画面に合わせてください。"
  cases x <;> simp [TextII.cantorDiagonal, TextII.cantorThreeMap]

NewDefinition TextII.CantorThree TextII.cantorThreeMap
NewTheorem TextII.cantorThreeDiagonal

Conclusion "三元集合の例：対角集合を計算を確認しました。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 集合の等号を所属の同値に変換します。 Lean：`apply Set.ext`\n2. 仮定を置くか、任意の対象を固定する。 任意の元 x を取ります。 Lean：`intro x`\n3. 現在のゴールに対応する証明操作を行う。 三つの場合を調べ、それぞれ対角集合と写像の定義を展開します。 Lean：`cases x <;> simp [TextII.cantorDiagonal, TextII.cantorThreeMap]`"
