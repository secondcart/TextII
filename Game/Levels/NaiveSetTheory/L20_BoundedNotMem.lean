import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 20
Title "R(A)はAの元ではない"

Introduction "
A の元のうち自分自身に属さないものを集めて R とします。R 自身を代入した式には、R が A の元であるという条件が残ります。

途中で `E R R ↔ ¬E R R` が分かると、どの条件に使えるでしょうか。
"

/-- R(A)はAの元ではない。 -/
Statement {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : ¬ E R A := by
  Hint (strict := true) "{R} が {A} の元だと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hRA`"
  intro hRA
  Hint (strict := true) "前問に追加仮定を渡して自己所属とその否定の同値を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`have hi : {E} {R} {R} ↔ ¬ {E} {R} {R} := TextII.boundedRussellIff {E} {A} {R} {hR} {hRA}`"
  have hi : E R R ↔ ¬ E R R := TextII.boundedRussellIff E A R hR hRA
  Hint (strict := true) "命題とその否定の同値は矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.cantorNotIffNot ({E} {R} {R}) {hi}`"
  exact TextII.cantorNotIffNot (E R R) hi

NewTheorem TextII.boundedRussellIff

Conclusion "
### 紙の証明
R を A の元のうち自己所属しないものの集まりとする。R が A の元だと仮定して所属条件に R 自身を代入すると、R の自己所属とその否定が同値になる。したがって R は A の元にはなれない。
"
