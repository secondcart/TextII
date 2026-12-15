import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 3
Title "対角集合への所属条件"

Introduction "対角集合は、自分の像に属するかどうかを反転して作ります。a は元、f a は部分集合、a ∈ f a は命題です。"

/-- 対角集合への所属条件。 -/
Statement {α : Type*} (f : α → Set α) (a : α) : a ∈ TextII.cantorDiagonal f ↔ a ∉ f a := by
  Hint "対角集合の定義を展開すると左右は同じ命題です。"
  rfl

NewDefinition TextII.cantorDiagonal

Conclusion "対角集合への所属条件を確認しました。"
