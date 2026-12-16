import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 25
Title "二元集合の冪集合の要素数は4"

Introduction "
有限型の部分集合全体の個数は 2 の元の個数乗です。Fintype.card_set はこの公式を表します。
"

/-- 二元集合の冪集合の要素数は4。 -/
Statement : Fintype.card (Set Bool) = 4 := by
  Hint (strict := true) "冪集合の要素数の公式と直前の要素数の定理で 2 の2乗を計算します。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num [Fintype.card_set, TextII.cantorTwoCard]`"
  norm_num [Fintype.card_set, TextII.cantorTwoCard]

NewTheorem Fintype.card_set TextII.cantorTwoCard

Conclusion "
### 証明を振り返る
二つの元のそれぞれに含めるかどうかの二通りがあります。全部で 2² = 4 通りとなり、この小さな例でも濃度は増えます。
"
