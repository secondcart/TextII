import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 18
Title "限定されたRussellの対象も自己所属しない"

Introduction "
A の元のうち自分自身に属さないものを集めて R とします。R 自身を代入した式には、R が A の元であるという条件が残ります。

途中で `E R A ∧ ¬E R R` が分かると、どの条件に使えるでしょうか。
"

/-- 限定されたRussellの対象も自己所属しない。 -/
Statement {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : ¬ E R R := by
  Hint (strict := true) "{R} が自分自身に属すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hRR`"
  intro hRR
  Hint (strict := true) "{R} 自身への所属条件を順方向に適用します。"
  Hint (hidden := true) (strict := true) "入力例　`have h : {E} {R} {A} ∧ ¬ {E} {R} {R} := ({hR} {R}).mp {hRR}`"
  have h : E R A ∧ ¬ E R R := (hR R).mp hRR
  Hint (strict := true) "連言の第二成分が仮定と矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h}.2 {hRR}`"
  exact h.2 hRR

Conclusion "
### 証明を振り返る
R が自分自身に属すると仮定すると、所属条件の後半から R は自分自身に属さないと分かります。したがって自己所属は成立しません。
"
