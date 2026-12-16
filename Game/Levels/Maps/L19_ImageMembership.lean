import Game.Topics.Maps

World "Maps"
Level 19
Title "部分集合の像の所属条件"

Introduction "range は定義域全体の像、image は部分集合の像です。"

/-- 部分集合の像の所属条件。表示された命題を証明してください。 -/
Statement {α β : Type*} (f : α → β) (S : Set α) (y : β) : y ∈ Set.image f S ↔ ∃ x ∈ S, f x = y := by
  Hint "Set.image の定義から両辺は同じです。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewDefinition Set.image

Conclusion "部分集合の像では入力が S に属するという条件も必要です。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 Set.image の定義から両辺は同じです。 Lean：`rfl`"
