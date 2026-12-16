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
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewDefinition TextII.cantorDiagonal

Conclusion "対角集合への所属条件を確認しました。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 対角集合の定義を展開すると左右は同じ命題です。 Lean：`rfl`"
