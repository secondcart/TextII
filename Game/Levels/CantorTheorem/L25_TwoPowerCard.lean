import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 25
Title "二元集合の冪集合の要素数は4"

Introduction "有限型の部分集合全体の個数は 2 の元の個数乗です。Fintype.card_set はこの公式を表します。"

/-- 二元集合の冪集合の要素数は4。 -/
Statement : Fintype.card (Set Bool) = 4 := by
  Hint "冪集合の要素数の公式と直前の要素数の定理で 2 の2乗を計算します。"
  norm_num [Fintype.card_set, TextII.cantorTwoCard]

NewTheorem Fintype.card_set TextII.cantorTwoCard

Conclusion "二元集合の冪集合の要素数は4を確認しました。"
