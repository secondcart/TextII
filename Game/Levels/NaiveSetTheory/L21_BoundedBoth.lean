import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 21
Title "部分集合であることと元でないことは両立する"

Introduction "
A の元のうち自分自身に属さないものを集めて R とします。R 自身を代入した式には、R が A の元であるという条件が残ります。

ここで示すのは `TextII.ObjectSubset E R A ∧ ¬E R A` です。
"

/-- 部分集合であることと元でないことは両立する。 -/
Statement {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : TextII.ObjectSubset E R A ∧ ¬ E R A := by
  Hint (strict := true) "部分集合であることと元でないことを別々に示します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "{R} の元が必ず {A} の元になることを使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.boundedRussellSubset {E} {A} {R} {hR}`"
  exact TextII.boundedRussellSubset E A R hR
  Hint (strict := true) "直前に示した非所属の結果を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.boundedRussellNotMem {E} {A} {R} {hR}`"
  exact TextII.boundedRussellNotMem E A R hR

NewTheorem TextII.boundedRussellSubset TextII.boundedRussellNotMem

Conclusion "
### 紙の証明
R のすべての元を A の中から選んだので、R は A の部分集合である。一方、R 自身が A の元なら、R に所属条件を適用して自己所属とその否定が同値になってしまう。したがって R は A の元ではない。
"
