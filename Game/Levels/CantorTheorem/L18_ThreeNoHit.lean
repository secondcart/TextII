import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 18
Title "三元集合の例：対角集合はどの像とも異なる"

Introduction "三元集合の例：対角集合はどの像とも異なる。定義と仮定の意味を確認しながら証明しましょう。"

/-- 三元集合の例：対角集合はどの像とも異なる。 -/
Statement (x : TextII.CantorThree) : TextII.cantorDiagonal TextII.cantorThreeMap ≠ TextII.cantorThreeMap x := by
  Hint "すべての場合を再計算せず、一般定理を使います。"
  exact TextII.cantorDiagonalNe TextII.cantorThreeMap x


Conclusion "三元集合の例：対角集合はどの像とも異なるを確認しました。"
