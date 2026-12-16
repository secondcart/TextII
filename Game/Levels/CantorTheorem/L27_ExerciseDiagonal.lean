import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 27
Title "演習21.2(2)-A：対角集合を求める"

Introduction "false は自分の像に属し、true は自分の像に属しません。反転した対角集合は true だけを含みます。"

/-- 演習21.2(2)-A：対角集合を求める。 -/
Statement : TextII.cantorDiagonal TextII.cantorTwoMap = ({true} : Set Bool) := by
  Hint "集合の外延性を使います。"
  Hint (hidden := true) "入力例：`apply Set.ext`。変数名は画面に合わせてください。"
  apply Set.ext
  Hint "二元集合の任意の元 x を取ります。"
  Hint (hidden := true) "入力例：`intro x`。変数名は画面に合わせてください。"
  intro x
  Hint "false と true の両方で所属条件を確認します。"
  Hint (hidden := true) "入力例：`cases x <;> simp [TextII.cantorDiagonal, TextII.cantorTwoMap]`。変数名は画面に合わせてください。"
  cases x <;> simp [TextII.cantorDiagonal, TextII.cantorTwoMap]

NewDefinition TextII.cantorTwoMap
NewTheorem TextII.cantorExerciseDiagonal

Conclusion "演習21.2(2)-A：対角集合を求めるを確認しました。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 集合の外延性を使います。 Lean：`apply Set.ext`\n2. 仮定を置くか、任意の対象を固定する。 二元集合の任意の元 x を取ります。 Lean：`intro x`\n3. 現在のゴールに対応する証明操作を行う。 false と true の両方で所属条件を確認します。 Lean：`cases x <;> simp [TextII.cantorDiagonal, TextII.cantorTwoMap]`"
