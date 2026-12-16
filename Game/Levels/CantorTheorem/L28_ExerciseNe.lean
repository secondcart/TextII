import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 28
Title "二つの像と異なる"

Introduction "
二元集合を Bool で表します。false と true の二つを、それぞれ含めるかどうかで部分集合を区別できます。

二つの不一致を別々に示します。
"

/-- 二つの像と異なる。 -/
Statement : TextII.cantorDiagonal TextII.cantorTwoMap ≠ TextII.cantorTwoMap false ∧ TextII.cantorDiagonal TextII.cantorTwoMap ≠ TextII.cantorTwoMap true := by
  Hint (strict := true) "二つの不一致を別々に示します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "一般定理を false に適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.cantorDiagonalNe TextII.cantorTwoMap false`"
  exact TextII.cantorDiagonalNe TextII.cantorTwoMap false
  Hint (strict := true) "同じ一般定理を true に適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.cantorDiagonalNe TextII.cantorTwoMap true`"
  exact TextII.cantorDiagonalNe TextII.cantorTwoMap true

NewTheorem TextII.cantorExerciseNe

Conclusion "
### 紙の証明
対角集合は false の所属について false の像と異なり、true の所属について true の像と異なる。どちらの場合も所属の違う元を一つ示せるので集合は等しくない。
"
