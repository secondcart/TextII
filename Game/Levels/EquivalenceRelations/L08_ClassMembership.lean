import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 8
Title "同値類への所属の定義"

Introduction "eqClass R a は R x a が成立する x 全体の集合です。定義自体は任意の二項関係で可能ですが、同値類の性質には Equivalence R が必要です。"

/-- 同値類への所属の定義。表示された命題を証明してください。 -/
Statement {α : Type*} (R : α → α → Prop) (a x : α) : x ∈ TextII.eqClass R a ↔ R x a := by
  Hint "左辺と右辺は定義上同じ命題です。"
  Hint (hidden := true) "入力例：`rfl`。変数名は画面に合わせてください。"
  rfl

NewDefinition TextII.eqClass

Conclusion "同値類は元ではなく集合です。\n\n### 証明の流れとLeanの対応\n1. 両辺が定義上等しいことを確認する。 左辺と右辺は定義上同じ命題です。 Lean：`rfl`"
