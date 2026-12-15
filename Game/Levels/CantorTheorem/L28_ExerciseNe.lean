import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 28
Title "演習21.2(2)-B：二つの像と異なる"

Introduction "演習21.2(2)-B：二つの像と異なる。定義と仮定の意味を確認しながら証明しましょう。"

/-- 演習21.2(2)-B：二つの像と異なる。 -/
Statement : TextII.cantorDiagonal TextII.cantorTwoMap ≠ TextII.cantorTwoMap false ∧ TextII.cantorDiagonal TextII.cantorTwoMap ≠ TextII.cantorTwoMap true := by
  Hint "二つの不一致を別々に示します。"
  constructor
  Hint "一般定理を false に適用します。"
  exact TextII.cantorDiagonalNe TextII.cantorTwoMap false
  Hint "同じ一般定理を true に適用します。"
  exact TextII.cantorDiagonalNe TextII.cantorTwoMap true

NewTheorem TextII.cantorExerciseNe

Conclusion "演習21.2(2)-B：二つの像と異なるを確認しました。"
