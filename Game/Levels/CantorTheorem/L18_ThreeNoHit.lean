import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 18
Title "三元集合の例：対角集合はどの像とも異なる"

Introduction "
各行の見出しが、その行に書かれた集合に入っているかを調べます。入っていなかった行の見出しだけを対角集合に入れます。

すべての場合を再計算せず、一般定理を使います。
"

/-- 三元集合の例：対角集合はどの像とも異なる。 -/
Statement (x : TextII.CantorThree) : TextII.cantorDiagonal TextII.cantorThreeMap ≠ TextII.cantorThreeMap x := by
  Hint (strict := true) "すべての場合を再計算せず、一般定理を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.cantorDiagonalNe TextII.cantorThreeMap {x}`"
  exact TextII.cantorDiagonalNe TextII.cantorThreeMap x

Conclusion "
### 証明を振り返る
入力ごとに自分自身の所属が対角集合と行き先とで異なります。三つの値を一つずつ比較し直さなくても、同じ理由で全ての一致を排除できます。
"
