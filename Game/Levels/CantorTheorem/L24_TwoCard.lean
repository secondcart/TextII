import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 24
Title "二元集合の要素数は2"

Introduction "
二元集合を Bool で表します。false と true の二つを、それぞれ含めるかどうかで部分集合を区別できます。

まず手で候補を挙げてから、有限個の計算で予想を確かめます。
"

/-- 二元集合の要素数は2。 -/
Statement : Fintype.card Bool = 2 := by
  Hint (strict := true) "Bool の有限型インスタンスから要素数を計算します。"
  Hint (hidden := true) (strict := true) "入力例　`decide`"
  decide

Conclusion "
### 証明を振り返る
二つの異なる値を一度ずつ数えると要素数は 2 です。この個数を基に、次に部分集合の選び方を数えられます。
"
