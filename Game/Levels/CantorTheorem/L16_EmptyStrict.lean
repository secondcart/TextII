import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 16
Title "空集合にもCantorの定理が成立"

Introduction "
空の型から出る写像も考えられます。空の型の部分集合は空集合ただ一つです。その部分集合の集まりが空かどうか考えましょう。

ここで示すのは `TextII.SizeLT Empty (Set Empty)` です。
"

/-- 空集合にもCantorの定理が成立。 -/
Statement : TextII.SizeLT Empty (Set Empty) := by
  Hint (strict := true) "一般定理に空の型を代入します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.cantorStrict Empty`"
  exact TextII.cantorStrict Empty

NewTheorem TextII.cantorStrict

Conclusion "
### 紙の証明
空の型からその冪集合への単射は空の写像で与えられる。一方、冪集合には空集合が一つの元として含まれているので、空の型からの写像は全射になれない。よって真の大小が成り立つ。
"
