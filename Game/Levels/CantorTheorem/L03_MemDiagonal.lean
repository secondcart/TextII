import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 3
Title "対角集合への所属条件"

Introduction "
対角集合は、自分の像に属するかどうかを反転して作ります。a は元、f a は部分集合、a ∈ f a は命題です。
"

/-- 対角集合への所属条件。 -/
Statement {α : Type*} (f : α → Set α) (a : α) : a ∈ TextII.cantorDiagonal f ↔ a ∉ f a := by
  Hint (strict := true) "対角集合の定義を展開すると左右は同じ命題です。"
  Hint (hidden := true) (strict := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.cantorDiagonal

Conclusion "
### 証明を振り返る
対角集合は各 x について、x が f x に入らないときだけ x を採用します。したがって f x とは少なくとも x の所属が逆になります。
"
