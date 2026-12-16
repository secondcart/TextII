import Game.Topics.Maps

World "Maps"
Level 12
Title "像への所属を存在量化で読む"

Introduction "終域は型 β 全体ですが、像は実際に値として現れる元の集合です。"

/-- 像への所属を存在量化で読む。表示された命題を証明してください。 -/
Statement {α β : Type*} (f : α → β) (y : β) : y ∈ Set.range f ↔ ∃ x, f x = y := by
  Hint "Set.range の定義そのものです。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewDefinition Set.range

Conclusion "像に属することは、その値を与える入力が存在することです。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 Set.range の定義そのものです。 Lean：`rfl`"
