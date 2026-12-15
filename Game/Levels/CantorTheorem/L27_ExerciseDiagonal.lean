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
  apply Set.ext
  Hint "二元集合の任意の元 x を取ります。"
  intro x
  Hint "false と true の両方で所属条件を確認します。"
  cases x <;> simp [TextII.cantorDiagonal, TextII.cantorTwoMap]

NewDefinition TextII.cantorTwoMap
NewTheorem TextII.cantorExerciseDiagonal

Conclusion "演習21.2(2)-A：対角集合を求めるを確認しました。"
