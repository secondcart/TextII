import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 17
Title "補充演習A：R(A)はAの部分集合"

Introduction "
A の元のうち自分自身に属さないものを集めて R とします。R 自身を代入した式には、R が A の元であるという条件が残ります。

途中で `E x A ∧ ¬E x x` が分かると、どの条件に使えるでしょうか。
"

/-- 補充演習A：R(A)はAの部分集合。 -/
Statement {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) : TextII.ObjectSubset E R A := by
  Hint (strict := true) "{R} に属する任意の対象 x を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "限定された所属条件の順方向を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`have h : {E} {x} {A} ∧ ¬ {E} {x} {x} := ({hR} {x}).mp {hx}`"
  have h : E x A ∧ ¬ E x x := (hR x).mp hx
  Hint (strict := true) "連言の第一成分が {A} への所属です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h}.1`"
  exact h.1

NewDefinition TextII.ObjectSubset

Conclusion "
### 紙の証明
R の元 x は、限定された所属条件から A の元であり、さらに自己所属しない。このうち前半を使えば、R のすべての元が A に入る。これが R が A の部分集合だという主張である。
"
